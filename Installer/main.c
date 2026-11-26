#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <stdarg.h>
#include <stdbool.h>
#include <malloc.h>
#include <pspsdk.h>
#include <pspkernel.h>
#include <pspdebug.h>
#include <pspctrl.h>
#include <pspsuspend.h>
#include <psppower.h>
#include <pspreg.h>

#include <systemctrl_ark.h>
#include <cfwmacros.h>
#include <libpsardumper.h>
#include <pspdecrypt.h>
#include <kubridge.h>
#include <vlf.h>

#include "tm_package.h"

PSP_MODULE_INFO("VResurrection_Manager", 0x800, 2, 0);
PSP_HEAP_SIZE_KB(1024);
PSP_MAIN_THREAD_ATTR(0);


#define UPDATER_VER_STR "6.61"
#define UPDATER "661.PBP"
#define UPDATER_GO "661GO.PBP"

#define PRX_SIZE_661        		5718512
#define PRX_SIZE_661_GO        		6495584
#define LFLASH_FATFMT_UPDATER_SIZE    0x28A0
#define NAND_UPDATER_SIZE        	0x39D0
#define LFATFS_UPDATER_SIZE        	0xE970

#define PSAR_SIZE_661    26848656
#define PSAR_SIZE_661_GO    21569584

char boot_path[256];

char error_msg[256];
static int g_running = 0, g_cancel = 0;
static SceUID install_thid = -1;
static int go = 0;


////////////////////////////////////////////////////////////////////
// big buffers for data. Some system calls require 64 byte alignment

// big enough for the full PSAR file
static u8 *g_dataPSAR;
static u8 *g_dataOut;
static u8 *g_dataOut2;   

static int PSAR_BUFFER_SIZE;
static const int SMALL_BUFFER_SIZE = 2500000;

static char flash_table[14][0x4000];
static int flash_table_size[14];

// Gui vars
int begin_install_text;
int install_status;
char st_text[256];
int progress_bar, progress_text;
char pg_text[20];

void ErrorExit(int milisecs, char *fmt, ...)
{
    va_list list;
    char msg[256];    

    va_start(list, fmt);
    vsprintf(msg, fmt, list);
    va_end(list);

    if (!g_running)
    {
        vlfGuiMessageDialog(msg, VLF_MD_TYPE_ERROR | VLF_MD_BUTTONS_NONE);
        sceKernelDelayThread(milisecs*1000);
        sceKernelExitGame();
    }
    else
    {
        strcpy(error_msg, msg);
        g_running = 0;
    }
    
    sceKernelSleepThread();
}


////////////////////////////////////////////////////////////////////
// Install root selection (ms0: normally, ef0: fallback on PSP Go)

static char g_root[8] = "ms0:";   // device the DC files get installed to
static int  g_raw_skip_code = 0;  // error from msstor0: when the IPL step was skipped
static int  g_raw_ipl_ok = 1;     // only write the MS IPL when installing to a real ms0:

// Builds "<root>/TM/DCARK<suffix>". Rotating buffers so several calls can be used in one expression.
static char *DCP(const char *suffix)
{
    static char bufs[4][192];
    static int idx = 0;
    char *b = bufs[idx];
    idx = (idx + 1) % 4;
    snprintf(b, sizeof(bufs[0]), "%s/TM/DCARK%s", g_root, suffix);
    return b;
}

// Builds "<root><suffix>".
static char *ROOTP(const char *suffix)
{
    static char bufs[4][192];
    static int idx = 0;
    char *b = bufs[idx];
    idx = (idx + 1) % 4;
    snprintf(b, sizeof(bufs[0]), "%s%s", g_root, suffix);
    return b;
}

// Returns 0 if we can create a folder and write+read back a file on the given device.
// Returns a negative error code otherwise.
static int ProbeWritable(const char *root)
{
    char dir[64], file[80];
    const char data[8] = "DCARK";
    char back[8] = {0};

    snprintf(dir, sizeof(dir), "%s/TM", root);
    snprintf(file, sizeof(file), "%s/.dcwrite.tmp", dir);

    int r = sceIoMkdir(dir, 0777);
    if (r < 0 && (unsigned int)r != 0x80010011) // already exists is fine
    {
        SceIoStat st;
        if (sceIoGetstat(dir, &st) < 0 || !FIO_S_ISDIR(st.st_mode))
            return r;
    }

    SceUID fd = sceIoOpen(file, PSP_O_WRONLY | PSP_O_CREAT | PSP_O_TRUNC, 0777);
    if (fd < 0)
        return fd;
    int w = sceIoWrite(fd, data, sizeof(data));
    sceIoClose(fd);
    if (w != (int)sizeof(data))
    {
        sceIoRemove(file);
        return -1;
    }

    fd = sceIoOpen(file, PSP_O_RDONLY, 0);
    if (fd < 0)
    {
        sceIoRemove(file);
        return fd;
    }
    int rd = sceIoRead(fd, back, sizeof(data));
    sceIoClose(fd);
    sceIoRemove(file);

    if (rd != (int)sizeof(data) || memcmp(back, data, sizeof(data)) != 0)
        return -2;

    return 0;
}

// Picks ms0: if writable (original behaviour). On a Go with no usable ms0: falls back to ef0:.
static void SelectInstallRoot(void)
{
    // ARK_DC_PATH comes from the ARK SDK headers. All paths here assume it is "ms0:/TM/DCARK".
    // Refuse to continue (before writing anything) if that assumption is wrong.
    if (strcmp(ARK_DC_PATH, "ms0:/TM/DCARK") != 0)
    {
        ErrorExit(1000, "Unexpected install path %s.\n", ARK_DC_PATH);
    }

    int res_ms = ProbeWritable("ms0:");
    if (res_ms == 0)
    {
        strcpy(g_root, "ms0:");
        g_raw_ipl_ok = 1;
        return;
    }

    if (go)
    {
        int res_ef = ProbeWritable("ef0:");
        if (res_ef == 0)
        {
            strcpy(g_root, "ef0:");
            g_raw_ipl_ok = 0; // never write the MS IPL sectors when not on a real ms0:
            return;
        }
        ErrorExit(1000, "Cannot write to ms0: (0x%08X) or ef0: (0x%08X).\n", res_ms, res_ef);
    }

    ErrorExit(1000, "Cannot write to ms0: (0x%08X).\n", res_ms);
}

////////////////////////////////////////////////////////////////////
// File helpers

int ReadFile(const char *file, int seek, void *buf, int size);
int WriteFile(char *file, void *buf, int size);
void *malloc64(int size);

int CopyFile(char* orig, char* dest){
    #define BUF_SIZE (16*1024)
    static u8 buf[BUF_SIZE];
    int fdr = sceIoOpen(orig, PSP_O_RDONLY, 0777);
    if (fdr < 0) return fdr;
    int fdw = sceIoOpen(dest, PSP_O_WRONLY|PSP_O_CREAT|PSP_O_TRUNC, 0777);
    if (fdw < 0){
        sceIoClose(fdr);
        return fdw;
    }
    int ret = 0;
    while (1){
        int read = sceIoRead(fdr, buf, BUF_SIZE);
        if (read < 0) { ret = read; break; }
        if (read == 0) break;
        if (sceIoWrite(fdw, buf, read) != read) { ret = -1; break; }
    }
    sceIoClose(fdr);
    if (sceIoClose(fdw) < 0 && ret == 0) ret = -1;
    return ret;
}

void* ReadWholeFile(const char* path, size_t* size)
{
    SceUID fd = sceIoOpen(path, PSP_O_RDONLY, 0);
    if (fd < 0)
        return NULL;

    *size = sceIoLseek(fd, 0, PSP_SEEK_END);
    sceIoLseek(fd, 0, PSP_SEEK_SET);
    
    if (*size <= 0)
    {
       	sceIoClose(fd);
      	return NULL;
    }

    void* data = malloc64(*size);
    if (data == NULL){
        sceIoClose(fd);
        return NULL;
    }

    int read = sceIoRead(fd, data, *size);
    
    sceIoClose(fd);
    
    if (read < *size){
        free(data);
        return NULL;
    }

    return data;
}

static int FindTablePath(char *table, int table_size, char *number, char *szOut) {
    int i, j, k;
    for (i = 0; i < table_size - 5; i++) {
        if (strncmp(number, table+i, 5) == 0) {
        	for (j = 0, k = 0; ; j++, k++) {
        		if (table[i+j+6] < 0x20) {
        			szOut[k] = 0;
        			break;
        		}

        		if (table[i+5] == '|' && strncmp(table+i+6, "flash", 5) == 0 && j == 6) {
        			szOut[6] = ':';
        			szOut[7] = '/';
        			k++;
        		} else if (table[i+5] == '|' && strncmp(table+i+6, "ipl", 3) == 0 && j == 3) {
        			szOut[3] = ':';
        			szOut[4] = '/';
        			k++;
        		} else
        		{
        			szOut[k] = table[i+j+6];
        		}
        	}

        	return 1;
        }
    }

    return 0;
}

int get_registry_value(const char *dir, const char *name, int *val);


int LoadStartModule(char *module, int partition)
{
    SceUID mod = kuKernelLoadModule(module, 0, NULL);

    if (mod < 0)
        return mod;

    return sceKernelStartModule(mod, 0, NULL, NULL, NULL);
}

int last_percentage = -1;
int last_time;

int DoProgressUpdate(void *param)
{
    vlfGuiProgressBarSetProgress(progress_bar, last_percentage);
    vlfGuiSetText(progress_text, pg_text);
    
    return VLF_EV_RET_REMOVE_HANDLERS;
}

void ClearProgress()
{
    last_time = 0;
    last_percentage = -1;
}

void SetProgress(int percentage, int force)
{
    int st =  sceKernelGetSystemTimeLow();
    
    if (force || (percentage > last_percentage && st >= (last_time+520000)))
    {    	
        sprintf(pg_text, "%d%%", percentage);
        last_percentage = percentage;
        last_time = st;
        vlfGuiAddEventHandler(0, -2, DoProgressUpdate, NULL);
    }
}

int DoStatusUpdate(void *param)
{
    vlfGuiSetText(install_status, st_text);
    return VLF_EV_RET_REMOVE_HANDLERS;
}

void SetStatus(char *status)
{
    strcpy(st_text, status);
    vlfGuiAddEventHandler(0, -2, DoStatusUpdate, NULL);
}

void SetPSARProgress(int value, int max, int force)
{
    u32 prog;

    prog = ((88 * value) / max) + 7;

    SetProgress(prog, force);
}

void CancelInstall()
{
    install_thid = -1;
    g_running = 0;
    sceKernelExitDeleteThread(0);
}

int is5Dnum(char *str) {
    int len = strlen(str);
    if (len != 5)
        return 0;

    int i;
    for (i = 0; i < len; i++) {
        if (str[i] < '0' || str[i] > '9')
        	return 0;
    }

    return 1;
}

int isVitaFile(char* filename){
    return (   strstr(filename, "psv")  !=NULL // PS Vita btcnf replacement, not used on PSP
            || strstr(filename, "psx")  !=NULL // PS Vita POPS btcnf replacement, not used on PSP
            || strstr(filename, "660")  !=NULL // PSP 6.60 modules can be used on Vita, not needed for PSP
            || strstr(filename, "vita") !=NULL // Vita modules
    );
}

static const char* flash0_paths[] = {
    FLASH0_ARK,
    DEFAULT_ARK_PATH FLASH0_ARK,
    DEFAULT_ARK_PATH_GO FLASH0_ARK,
};

static const char* cipl_paths[] = {
    CIPL_ARK,
    "ms0:/PSP/GAME/CustomIPL/" CIPL_ARK,
    "ef0:/PSP/GAME/CustomIPL/" CIPL_ARK
};

static const char* tm_paths[] = {
    "TM.PKG",
    "ms0:/PSP/GAME/TimeMachine/TM.PKG",
    "ef0:/PSP/GAME/TimeMachine/TM.PKG"
};

static const char* pbp_paths[] = {
    "ms0:/" UPDATER,
    "ms0:/PSP/GAME/DC10/" UPDATER,
};

static const char* pbp_paths_go[] = {
    "ms0:/" UPDATER_GO,
    "ef0:/" UPDATER_GO,
    "ms0:/PSP/GAME/DC10/" UPDATER_GO,
    "ef0:/PSP/GAME/DC10/" UPDATER_GO,
};

const char* findPath(const char** paths, int count){
    for (int i=0; i<count; i++){
        SceIoStat stat;
        int found = sceIoGetstat(paths[i], &stat);
        if (found >= 0){
            return paths[i];
        }
    }
    ErrorExit(1000, "Unable to open archive %s\n", paths[0]);
    return NULL;
}

void extractArchive(const char* archive, const char* dest_path)
{
    int buf_size = 16 * 1024;
    unsigned char buf[buf_size];
    int path_len = strlen(dest_path)+1;
    static char filepath[ARK_PATH_SIZE];
    static char filename[ARK_PATH_SIZE];
    strcpy(filepath, dest_path);
    strcat(filepath, "/");
    
    int fdr = sceIoOpen(archive, PSP_O_RDONLY, 0777);
    
    if (fdr>=0){
        int filecount;
        sceIoRead(fdr, &filecount, sizeof(filecount));
        for (int i=0; i<filecount; i++){
            filepath[path_len] = '\0';
            int filesize;
            sceIoRead(fdr, &filesize, sizeof(filesize));

            unsigned char namelen;
            sceIoRead(fdr, &namelen, sizeof(namelen));

            sceIoRead(fdr, filename, namelen);
            filename[namelen] = '\0';
            
        	if (isVitaFile(filename)){ // check if file is not needed on PSP
                sceIoLseek(fdr, filesize, 1); // skip file
            }
            else{
        		strcat(filepath, (filename[0]=='/')?filename+1:filename);
        		int fdw = sceIoOpen(filepath, PSP_O_WRONLY|PSP_O_CREAT|PSP_O_TRUNC, 0777);
        		if (fdw < 0){
        			sceIoClose(fdr);
        			ErrorExit(1000, "Error writing %s.\n", filepath);
        		}
        		while (filesize>0){
        			int read = sceIoRead(fdr, buf, (filesize>buf_size)?buf_size:filesize);
        			sceIoWrite(fdw, buf, read);
        			filesize -= read;
        		}
        		sceIoClose(fdw);

        		if (i == filecount/2)
        		{
        			SetProgress(96, 1);
        		}
        		else if (i == filecount - 1)
        		{
        			SetProgress(97, 1);
        		}
        	}
        }
        sceIoClose(fdr);
    }
    else{
        ErrorExit(1000, "Unable to open archive %s\n", archive);
    }
}

void ExtractPrxs(int cbFile, SceUID fd)
{
    int psar_pos = 0;
    
    if (pspPSARInit(g_dataPSAR, g_dataOut, g_dataOut2) < 0)
    {
        ErrorExit(1000, "pspPSARInit failed!.\n");
    }   

    int error = 0;

    while (1)
    {
        char name[128];
        int cbExpanded;
        int pos;
        int signcheck;

        int res = pspPSARGetNextFile(g_dataPSAR, cbFile, g_dataOut, g_dataOut2, name, &cbExpanded, &pos, &signcheck);

        if (res < 0)
        {
        	if (error)			
        		ErrorExit(1000, "PSAR decode error, pos=0x%08X.\n", pos);

        	int dpos = pos-psar_pos;
        	psar_pos = pos;
        	
        	error = 1;
        	memmove(g_dataPSAR, g_dataPSAR+dpos, PSAR_BUFFER_SIZE-dpos);

        	if (sceIoRead(fd, g_dataPSAR+(PSAR_BUFFER_SIZE-dpos), dpos) <= 0)
        	{
        		ErrorExit(1000, "Error reading PBP.\n");
        	}
        	
        	pspPSARSetBufferPosition(psar_pos);

        	continue;
        	
        }
        else if (res == 0) /* no more files */
        {
        	break;
        }

        if (cbExpanded > 0)
        {
        	char szDataPath[128];

        	if (is5Dnum(name)) {
        		int num = atoi(name);

        		// Files from 01g-11g
        		if (num >= 1 && num <= 11) {
        			flash_table_size[num] = pspDecryptTable(g_dataOut2, g_dataOut, cbExpanded, 4);
        			if (flash_table_size[num] <= 0) {
        				ErrorExit(1000, "Cannot decrypt %02dg table.\n", num);
        			}

        			memcpy(flash_table[num], g_dataOut2, flash_table_size[num]);

        			error = 0;
        			continue;
        		} else {
        			if (num > 12) {
        				int found = 0;

        				int i;
        				for (i = 1; i <= 11; i++) {
        					if (flash_table_size[i] > 0) {
        						found = FindTablePath(flash_table[i], flash_table_size[i], name, name);
        						if (found)
        							break;
        					}
        				}

        				if (found) {
        					if (strncmp(name, "flash0", 6) == 0) {
        						sprintf(szDataPath, "%s/%s", DCP(""), name + 8);

        						res = WriteFile(szDataPath, g_dataOut2, cbExpanded);
        						if (res != cbExpanded) {
        							ErrorExit(1000, "Error writing %s (%d bytes).\n", szDataPath, cbExpanded);
        						}
        					}
        					else if (strstr(name, "ipl") == name)
        					{

        						int is1g = (strstr(name, "01g") != NULL);
        						int is2g = (strstr(name, "02g") != NULL);

        						if (is1g || is2g)
        						{
        							if (is2g)
        							{
        								cbExpanded = pspDecryptPRX(g_dataOut2, g_dataOut, cbExpanded);
        								if (cbExpanded <= 0)
        								{
        									ErrorExit(1000, "Cannot pre-decrypt 2000 IPL\n");
        								}
        								else
        								{
        									memcpy(g_dataOut2, g_dataOut, cbExpanded);
        								}	
        							}

        							if (is2g)
        							{
        								if (WriteFile(DCP("/ipl_02g.bin"), g_dataOut2, cbExpanded) != (cbExpanded))
        								{
        									ErrorExit(1000, "Error writing 02g ipl.\n");
        								}
        							}
        							else
        							{
        								if (WriteFile(DCP("/ipl_01g.bin"), g_dataOut2, cbExpanded) != (cbExpanded))
        								{
        									ErrorExit(1000, "Error writing 01g ipl.\n");
        								}
        							}

        							int cb1 = pspDecryptIPL1(g_dataOut2, g_dataOut, cbExpanded);
        							if (cb1 < 0)
        							{
        								ErrorExit(1000, "Error in IPL decryption.\n");
        							}

        							int cb2 = pspLinearizeIPL2(g_dataOut, g_dataOut2, cb1);
        							if (cb2 < 0)
        							{
        								ErrorExit(1000, "Error in IPL Linearize.\n");
        							}

        							sceKernelDcacheWritebackAll();

        							if (is2g)
        							{
        								if (WriteFile(DCP("/nandipl_02g.bin"), g_dataOut2, cb2) != (cb2))
        								{
        									ErrorExit(1000, "Error writing 02g ipl.\n");
        								}
        							}
        							else
        							{
        								if (WriteFile(DCP("/nandipl_01g.bin"), g_dataOut2, cb2) != (cb2))
        								{
        									ErrorExit(1000, "Error writing 01g ipl.\n");
        								}
        							}
        						}
        						else
        						{
        							cbExpanded = pspDecryptPRX(g_dataOut2, g_dataOut, cbExpanded);
        							if (cbExpanded <= 0)
        							{
        								ErrorExit(1000, "Cannot pre-decrypt 3000+ IPL\n");
        							}
        							else
        							{
        								memcpy(g_dataOut2, g_dataOut, cbExpanded);
        							}
        							
        							char iplpath[256];
        							char* iplname = strstr(name, "ipl_");
        							sprintf(iplpath, "%s/%s", DCP(""), iplname);

        							char* ext = strstr(iplpath, ".ipl");
        							if (ext) strcpy(ext, ".bin");

        							if (WriteFile(iplpath, g_dataOut2, cbExpanded) != (cbExpanded))
        							{
        								sprintf(iplpath, "Error writing %s/%s", DCP(""), iplname);
        								ErrorExit(1000, iplpath);
        							}
        						}
        					}
        				} else {
        					error = 0;
        					continue;
        				}
        			} else {
        				error = 0;
        				continue;
        			}
        		}
        	}		
        }

        SetPSARProgress(pos, cbFile, 0);
        scePowerTick(0);
        error = 0;

        if (g_cancel)
        {
        	sceIoClose(fd);
        	CancelInstall();
        	return;
        }
    }

    SetPSARProgress(1, 1, 1);
}

static void DescrambleUpdaterModule(u8 *inBuf, u8 *outBuf, int size)
{
    int a = 11;
    int b = 7;
    int c = 6;
    for (int i = 0; i < size; i++)
    {
        int d = (a + b) & 0xff;
        if (c + 1 == 0) {
        	ErrorExit(1000, "Error descrambling updater module\n");
        }

        outBuf[i] = (u8)d ^ inBuf[i];
        a = b % (c + 1) & 0xff;
        b = c;
        c = d;
    }
}

static void Extract661Modules()
{
    int size;
    u8 pbp_header[0x28];
    u8 *mod_buf;

    const char* pbp_path = NULL;
    if (go) {
        pbp_path = findPath(pbp_paths_go, NELEMS(pbp_paths_go));
    } else {
        pbp_path = findPath(pbp_paths, NELEMS(pbp_paths));
    }

    SetStatus("Extracting " UPDATER_VER_STR " updater modules...");

    if (ReadFile(pbp_path, 0, pbp_header, sizeof(pbp_header)) != sizeof(pbp_header))
    {
        ErrorExit(1000, "Error reading " UPDATER_VER_STR " updater header.\n");
    }

    if (go) {
        vlfGuiRemoveProgressBar(progress_bar);
        vlfGuiRemoveText(progress_text);
        SetStatus("GO Firmware Found. If you do not want\nto create DCARK for the GO\ndelete/rename 661GO.PBP first!");
        sceKernelDelayThread(5000000);
        SetStatus("Please wait...");
        progress_bar = vlfGuiAddProgressBar(136);
        progress_text = vlfGuiAddText(240, 148, "0%");
        vlfGuiSetTextAlignment(progress_text, VLF_ALIGNMENT_CENTER);

    }

    if (g_cancel)
    {
        CancelInstall();
    }

    u32 psar_offset;
    memcpy(&psar_offset, pbp_header + 0x20, sizeof(psar_offset));

    if(go) {

        if (ReadFile(pbp_path, psar_offset, g_dataPSAR, PRX_SIZE_661_GO) != PRX_SIZE_661_GO)
        {
        	ErrorExit(1000, "Invalid " UPDATER_GO ".\n");
        }

    }
    else {
        if (ReadFile(pbp_path, psar_offset, g_dataPSAR, PRX_SIZE_661) != PRX_SIZE_661)
        {
        	ErrorExit(1000, "Invalid " UPDATER ".\n");
        }
	} 

    if (g_cancel)
        CancelInstall();

    sceKernelDelayThread(10000);

    if(go) {
        size = pspDecryptPRX(g_dataPSAR, g_dataPSAR, PRX_SIZE_661_GO);
    }
    else {
        size = pspDecryptPRX(g_dataPSAR, g_dataPSAR, PRX_SIZE_661);
    }
    if (size <= 0)
    {
        ErrorExit(1000, "Error decrypting " UPDATER_VER_STR " updater.\n");
    }

    if (g_cancel)
        CancelInstall();

    sceKernelDelayThread(10000);

    if(go) {
        size = pspDecryptPRX(g_dataPSAR+0x5A43C0, g_dataOut, LFLASH_FATFMT_UPDATER_SIZE);
    }
    else {
        size = pspDecryptPRX(g_dataPSAR+0x4E6380, g_dataOut, LFLASH_FATFMT_UPDATER_SIZE);
    }
    if (size <= 0)
    {
        ErrorExit(1000, "Error decoding lflash_fatfmt_updater.prx: %p\n", g_dataPSAR);
    }

    if (WriteFile(DCP("/kd/lflash_fatfmt_updater.prx"), g_dataOut, size) != size)
    {
        ErrorExit(1000, "Error writing lflash_fatfmt_updater.prx.\n");
    }

    if(go) {
        mod_buf = (u8 *)g_dataPSAR+0x215c0;
    }
    else {
        mod_buf = (u8 *)g_dataPSAR+0x21880;
    }

    DescrambleUpdaterModule(mod_buf, mod_buf, LFATFS_UPDATER_SIZE);

    if (g_cancel)
        CancelInstall();

    sceKernelDelayThread(10000);

    size = pspDecryptPRX(mod_buf, g_dataOut, LFATFS_UPDATER_SIZE);
    if (size <= 0)
    {
        ErrorExit(1000, "Error decoding lfatfs_updater.prx\n");
    }

    if (WriteFile(DCP("/kd/lfatfs_updater.prx"), g_dataOut, size) != size)
    {
        ErrorExit(1000, "Error writing lfatfs_updater.prx.\n");
    }

    if (go) {
        mod_buf = (u8 *)g_dataPSAR+0x2ff40;
    }
    else {
        mod_buf = (u8 *)g_dataPSAR+0x30200;
    }

    DescrambleUpdaterModule(mod_buf, mod_buf, NAND_UPDATER_SIZE);

    if (g_cancel)
        CancelInstall();

    sceKernelDelayThread(10000);

    size = pspDecryptPRX(mod_buf, g_dataOut, NAND_UPDATER_SIZE);
    if (size <= 0)
    {
        ErrorExit(1000, "Error decoding emc_sm_updater.prx\n");
    }
    
    if (WriteFile(DCP("/kd/emc_sm_updater.prx"), g_dataOut, size) != size)
    {
        ErrorExit(1000, "Error writing emc_sm_updater.prx.\n");
    }
}

static void Extract661PSAR()
{
    SceUID fd;
    
    SetStatus("Extracting " UPDATER_VER_STR " modules... ");
    
    const char* pbp_path = NULL;
    if (go) {
        pbp_path = findPath(pbp_paths_go, NELEMS(pbp_paths_go));
    } else {
        pbp_path = findPath(pbp_paths, NELEMS(pbp_paths));
    }

    fd = sceIoOpen(pbp_path, PSP_O_RDONLY, 0);

    if (fd < 0)
    {
        ErrorExit(1000, "Incorrect or inexistant " UPDATER " or " UPDATER_GO " at root or ms0:/PSP/GAME/DC10/\n");
    }
    
    if(go) {
        sceIoLseek32(fd, 0x6351a5, PSP_SEEK_SET);
    }
    else {
        sceIoLseek32(fd, 0x577635, PSP_SEEK_SET);
    }
    sceIoRead(fd, g_dataPSAR, PSAR_BUFFER_SIZE);    

    if (g_cancel)
    {
        sceIoClose(fd);
        CancelInstall();
    }

    sceKernelDelayThread(10000);

    if (g_cancel)
    {
        sceIoClose(fd);
        CancelInstall();
    }

    if(go) {
        ExtractPrxs(PSAR_SIZE_661_GO, fd);
    }
    else {
        ExtractPrxs(PSAR_SIZE_661, fd);
    }
    sceIoClose(fd);
}

static void WriteTimeMachineFiles()
{
    if (CopyFile(DCP("/msipl.old"), DCP("/payload_01g.bin")) < 0){
        ErrorExit(1000, "Error copying payload_01g.bin");
    }

    if (CopyFile(DCP("/msipl.old"), DCP("/payload_02g.bin")) < 0){
        ErrorExit(1000, "Error copying payload_02g.bin");
    }
}

static void WriteDCFiles()
{
    
    if (CopyFile("usbdevice.prx", DCP("/kd/usbdevice.prx")) < 0
            && CopyFile("ms0:/PSP/LIBS/usbdevice.prx", DCP("/kd/usbdevice.prx")) < 0){
        ErrorExit(1000, "Error copying usbdevice.prx");
    }

    if (CopyFile("iop.prx", DCP("/kd/iop.prx")) < 0
            && CopyFile("ms0:/PSP/LIBS/iop.prx", DCP("/kd/iop.prx")) < 0){
        ErrorExit(1000, "Error copying iop.prx");
    }

    if (CopyFile("ipl_update.prx", DCP("/kd/ipl_update.prx")) < 0
            && CopyFile("ms0:/PSP/LIBS/ipl_update.prx", DCP("/kd/ipl_update.prx")) < 0){
        ErrorExit(1000, "Error copying ipl_update.prx");
    }

    if (CopyFile("pspdecrypt.prx", DCP("/kd/pspdecrypt.prx")) < 0
            && CopyFile("ms0:/PSP/LIBS/pspdecrypt.prx", DCP("/kd/pspdecrypt.prx")) < 0){
        ErrorExit(1000, "Error copying pspdecrypt.prx");
    }

    if (CopyFile("idsregeneration.prx", DCP("/kd/idsregeneration.prx")) < 0
            && CopyFile("ms0:/PSP/LIBS/idsregeneration.prx", DCP("/kd/idsregeneration.prx")) < 0){
        ErrorExit(1000, "Error copying idsregeneration.prx");
    }

    if (CopyFile("lflash_fdisk.prx", DCP("/kd/lflash_fdisk.prx")) < 0
            && CopyFile("ms0:/PSP/LIBS/lflash_fdisk.prx", DCP("/kd/lflash_fdisk.prx")) < 0){
        ErrorExit(1000, "Error copying lflash_fdisk.prx");
    }

    if (CopyFile("intraFont-vlf.prx", DCP("/vsh/module/intrafont.prx")) < 0
            && CopyFile("ms0:/PSP/LIBS/intraFont-vlf.prx", DCP("/vsh/module/intrafont.prx")) < 0){
        ErrorExit(1000, "Error copying intrafont.prx");
    }

    if (CopyFile("vlf.prx", DCP("/vsh/module/vlf.prx")) < 0
            && CopyFile("ms0:/PSP/LIBS/vlf.prx", DCP("/vsh/module/vlf.prx")) < 0){
        ErrorExit(1000, "Error copying vlf.prx");
    }
}

int ReadSector(int sector, void *buf, int count)
{
    SceUID fd = sceIoOpen("msstor0:", PSP_O_RDONLY, 0);
    if (fd < 0)
        return fd;

    sceIoLseek(fd, sector*512, PSP_SEEK_SET);
    int read = sceIoRead(fd, buf, count*512);

    if (read > 0)
        read /= 512;

    sceIoClose(fd);
    return read;
}

int WriteSector(int sector, void *buf, int count)
{
    SceUID fd = sceIoOpen("msstor0:", PSP_O_WRONLY, 0);
    if (fd < 0)
        return fd;

    sceIoLseek(fd, sector*512, PSP_SEEK_SET);
    int written = sceIoWrite(fd, buf, count*512);

    if (written > 0)
        written /= 512;

    sceIoClose(fd);
    return written;
}

char *GetKeyName(u32 key)
{
    if (key == PSP_CTRL_SELECT)
        return "SELECT";

    if (key == PSP_CTRL_START)
        return "START";

    if (key == PSP_CTRL_UP)
        return "UP";

    if (key == PSP_CTRL_DOWN)
        return "DOWN";

    if (key == PSP_CTRL_LEFT)
        return "LEFT";

    if (key == PSP_CTRL_RIGHT)
        return "RIGHT";

    if (key == PSP_CTRL_SQUARE)
        return "SQUARE";

    if (key == PSP_CTRL_CIRCLE)
        return "CIRCLE";

    if (key == PSP_CTRL_CROSS)
        return "CROSS";

    if (key == PSP_CTRL_LTRIGGER)
        return "L";

    if (key == PSP_CTRL_TRIANGLE)
        return "TRIANGLE";

    if (key == PSP_CTRL_RTRIGGER)
        return "R";

    return NULL;
}

int install_iplloader()
{
    int res;
    int abs_sec,ttl_sec;
    int signature;
    int type;
    int free_sectors;

    if (g_raw_ipl_ok)
    {
    SetStatus("Installing iplloader... ");

    res = ReadSector(0, g_dataOut, 1);
    if (res != 1 && go)
    {
        // On a Go the raw Memory Stick device may not exist (e.g. no M2 / internal storage only).
        // We only READ here, nothing has been written to it. Skip the boot sector write safely.
        g_raw_ipl_ok = 0;
        g_raw_skip_code = res;
    }
    else if (res != 1)
    {
        ErrorExit(1000, "Error 0x%08X in ReadSector.\n", res);
    }
    }

    if (g_raw_ipl_ok)
    {

    abs_sec   = g_dataOut[0x1c6]|(g_dataOut[0x1c7]<<8)|(g_dataOut[0x1c8]<<16)|(g_dataOut[0x1c9]<<24);
    ttl_sec   = g_dataOut[0x1ca]|(g_dataOut[0x1cb]<<8)|(g_dataOut[0x1cc]<<16)|(g_dataOut[0x1cd]<<24);
    signature = g_dataOut[0x1fe]|(g_dataOut[0x1ff]<<8);
    type      = g_dataOut[0x1c2];

    if (signature != 0xAA55)
    {
        ErrorExit(1000, "Invalid signature 0x%04X\n", signature);
    }

    free_sectors = (abs_sec-0x10);
    if (free_sectors < 32)
    {
	ErrorExit(1000, "The install failed.\n"
        	        "Contact the Sony Computer Entertainment technical support line for assistance.\n"
        				"(ffffffff)\n\n"
        	            "Just kidding. Please use PSP Tool to format your memory stick.\n"
			    "https://github.com/krazynez/psptool\n");
    }

    if (g_cancel)
        CancelInstall();
    }

    char default_config[96];
    snprintf(default_config, sizeof(default_config), "NOTHING = \"%s/TM/DCARK/tm_mloader.bin\";", g_root);

    if (g_raw_ipl_ok)
    {
        int msipl_size = 0;
        void* msipl_buf = ReadWholeFile(DCP("/msipl.bin"), &msipl_size);
        if (!msipl_buf || msipl_size < 32 * 512)
        {
            ErrorExit(1000, "Cannot read msipl.bin.\n");
        }
        res = WriteSector(0x10, msipl_buf, 32);
        free(msipl_buf);
        if (res != 32)
        {
            ErrorExit(1000, "Error 0x%08X in WriteSector.\n", res);
        }
    }
    else
    {
        SetStatus("Skipping MS IPL (no raw ms device)...");
    }

    SceIoStat stat;

    if (sceIoGetstat(ROOTP("/TM/config.txt"), &stat) < 0)
    {
        WriteFile(ROOTP("/TM/config.txt"), default_config, strlen(default_config));
        return 0;
    }
    
    return 1;
}

int OnProgramFinish(int enter)
{
    if (enter)
    {
        g_running = 0;
        return VLF_EV_RET_REMOVE_HANDLERS;
    }

    return VLF_EV_RET_NOTHING;
}

char text[256];

int OnInstallFinish(void *param)
{
    int key_install = *(int *)param;
    
    vlfGuiCancelBottomDialog();
    vlfGuiRemoveProgressBar(progress_bar);
    vlfGuiRemoveText(progress_text);
    vlfGuiRemoveText(install_status);

    if (key_install)
    {
        install_status = vlfGuiAddText(80, 90, "");
    }
    else
    {
        install_status = vlfGuiAddText(150, 90, "");
    }    
    
    
    vlfGuiSetText(install_status, text);
    vlfGuiCustomBottomDialog(NULL, "Exit", 1, 0, VLF_DEFAULT, OnProgramFinish);
    return VLF_EV_RET_REMOVE_HANDLERS;
}

int OnPaintListenKeys(void *param)
{
    vlfGuiCancelBottomDialog();
    vlfGuiRemoveProgressBar(progress_bar);
    vlfGuiRemoveText(progress_text);
    vlfGuiRemoveText(install_status);

    install_status = vlfGuiAddText(80, 90, "");
    vlfGuiSetText(install_status, text);

    progress_bar = -1;
    progress_text = -1;

    return VLF_EV_RET_REMOVE_HANDLERS;
}

int install_thread(SceSize args, void *argp)
{
    int i;

    sceIoChdir(boot_path);
    const char *tm_package = findPath(tm_paths, NELEMS(tm_paths));
    if (ExtractTimeMachineFiles(tm_package, 0, NULL) < 0)
        ErrorExit(1000, "Invalid TM.PKG or missing DC modules.\n");

    // Decide where to install (ms0:, or ef0: on a Go) and verify it is writable BEFORE touching anything.
    SelectInstallRoot();
    
    vlfGuiRemoveText(begin_install_text);
    install_status = vlfGuiAddText(80, 100, "Creating directories...");

    progress_bar = vlfGuiAddProgressBar(136);    
    progress_text = vlfGuiAddText(240, 148, "0%");
    vlfGuiSetTextAlignment(progress_text, VLF_ALIGNMENT_CENTER);

    sceIoMkdir(ROOTP("/TM"), 0777);
    sceIoMkdir(DCP(""), 0777);
    sceIoMkdir(DCP("/codepage"), 0777);
    sceIoMkdir(DCP("/data"), 0777);
    sceIoMkdir(DCP("/data/cert"), 0777);
    sceIoMkdir(DCP("/data/cert"), 0777);
    sceIoMkdir(DCP("/dic"), 0777);
    sceIoMkdir(DCP("/font"), 0777);
    sceIoMkdir(DCP("/gps"), 0777);
    sceIoMkdir(DCP("/kd"), 0777);
    sceIoMkdir(DCP("/kd/resource"), 0777);
    sceIoMkdir(DCP("/net"), 0777);
    sceIoMkdir(DCP("/net/http"), 0777);
    sceIoMkdir(DCP("/vsh"), 0777);
    sceIoMkdir(DCP("/vsh/etc"), 0777);
    sceIoMkdir(DCP("/vsh/module"), 0777);
    sceIoMkdir(DCP("/vsh/resource"), 0777);
    sceIoMkdir(DCP("/vsh/theme"), 0777);
    sceIoMkdir(DCP("/registry"), 0777);
    sceIoMkdir(DCP("/" DEFAULT_ARK_FOLDER), 0777);

    if (g_cancel)
        CancelInstall();
    
    sceKernelDelayThread(800000);
    SetProgress(1, 1);    

    Extract661Modules();
    if (g_cancel)
        CancelInstall();

    sceKernelDelayThread(250000);
    SetProgress(7, 1);

    Extract661PSAR();
    if (g_cancel)
        CancelInstall();

    sceKernelDelayThread(250000);
    SetProgress(95, 1);

    // Install DC files
    SetStatus("Extracting " DC10_ARK);
    extractArchive(DC10_ARK, DCP(""));

    // Install ARK files
    SetStatus("Extracting " FLASH0_ARK);
    extractArchive(findPath(flash0_paths, NELEMS(flash0_paths)), DCP(""));
    CopyFile(DEFAULT_ARK_PATH VSH_MENU, VSH_MENU_DC);

    // Install cIPL files
    SetStatus("Extracting " CIPL_ARK);
    extractArchive(findPath(cipl_paths, NELEMS(cipl_paths)), DCP(""));

    sceKernelDelayThread(250000);
    SetProgress(98, 1);

    SetStatus("Writing Time Machine files...");

    if (ExtractTimeMachineFiles(tm_package, 1, g_root) < 0)
        ErrorExit(1000, "Error extracting Time Machine files from TM.PKG.\n");
    WriteTimeMachineFiles();

    SetStatus("Writing DC files...");

    WriteDCFiles();

    SetStatus("Copying registry...");

    i = ReadFile("flash1:/registry/system.dreg", 0, g_dataOut, SMALL_BUFFER_SIZE);
    if (i <= 0)
    {
        ErrorExit(1000, "Error reading system.dreg.\n");
    }

    if (g_cancel)
        CancelInstall();

    if (WriteFile(DCP("/registry/system.dreg"), g_dataOut, i) != i)
    {
        ErrorExit(1000, "Error writing system.dreg.\n");
    }

    i = ReadFile("flash1:/registry/system.ireg", 0, g_dataOut, SMALL_BUFFER_SIZE);
    if (i <= 0)
    {
        ErrorExit(1000, "Error reading system.ireg.\n");
    }

    if (g_cancel)
        CancelInstall();
    
    if (WriteFile(DCP("/registry/system.ireg"), g_dataOut, i) != i)
    {
        ErrorExit(1000, "Error writing system.ireg.\n");
    }

    i = ReadFile("flash2:/act.dat", 0, g_dataOut, SMALL_BUFFER_SIZE);
    if (i > 0)
    {
        if (WriteFile(DCP("/act.dat"), g_dataOut, i) != i)
        {
        	ErrorExit(1000, "Error writing act.dat.\n");
        }
    }

    if (g_cancel)
        CancelInstall();

    sceKernelDelayThread(380000);
    SetProgress(99, 1);

    int key_install = install_iplloader();
    if (g_cancel)
        CancelInstall();

    install_thid = -1;
    sceKernelDelayThread(380000);
    SetProgress(100, 1);
    sceKernelDelayThread(1200000);

    strcpy(text, "");
    strcat(text, "\n");
    strcat(text, "Installation completed.");
    if (!g_raw_ipl_ok)
    {
        char note[160];
        snprintf(note, sizeof(note), "\nFiles installed to %s\nBoot IPL was NOT modified (0x%08X).", g_root, g_raw_skip_code);
        strcat(text, note);
    }

    sceKernelDelayThread(100000);
    vlfGuiAddEventHandler(0, -1, OnInstallFinish, &key_install);
    sceKernelDelayThread(800000);

    install_thid = -1;
    return sceKernelExitDeleteThread(0);
}

int OnCancelInstall(int enter)
{
    if (!enter)
    {
        if (vlfGuiMessageDialog("Are you sure you want to cancel?", VLF_MD_TYPE_NORMAL | VLF_MD_BUTTONS_YESNO | VLF_MD_INITIAL_CURSOR_NO) == VLF_MD_YES)
        {
        	if (install_thid >= 0)
        	{
        		int is = install_status;

        		install_status = -1;				
        		vlfGuiSetText(is, "Cancelling...");
        		g_cancel = 1;				
        	}
        	else
        	{
        		g_running = 0;
        	}

        	return VLF_EV_RET_REMOVE_HANDLERS;
        }
    }
    
    return VLF_EV_RET_NOTHING;
}

int OnInstallBegin(void *param)
{
    install_thid = sceKernelCreateThread("install_thread", install_thread, 0x18, 0x10000, 0, NULL);
    if (install_thid >= 0)
    {
        sceKernelStartThread(install_thid, 0, 0);
    }

    return VLF_EV_RET_REMOVE_HANDLERS;
}


int app_main()
{
    int theme;

    SceUID ef0;
    if ((ef0=sceIoDopen("ef0:/")) >= 0){
        go = 1;
        sceIoDclose(ef0);
    }

    vlfGuiSystemSetup(1, 1, 1);

    if (sceKernelDevkitVersion() < 0x02070110)
    {
        ErrorExit(1000, "This program requires 2.71 or higher.\n",
        	             "If you are in a cfw, please reexecute psardumper on the higher kernel.\n");
    }

    SceUID mod = LoadStartModule("libpsardumper.prx", PSP_MEMORY_PARTITION_KERNEL);
    if (mod < 0) mod = LoadStartModule("ms0:/PSP/LIBS/libpsardumper.prx", PSP_MEMORY_PARTITION_KERNEL);
    if (mod < 0)
    {
        ErrorExit(1000, "Error 0x%08X loading/starting libpsardumper.prx.\n", mod);
    }

    mod = LoadStartModule("pspdecrypt.prx", PSP_MEMORY_PARTITION_KERNEL);
    if (mod < 0) mod = LoadStartModule("ms0:/PSP/LIBS/pspdecrypt.prx", PSP_MEMORY_PARTITION_KERNEL);
    if (mod < 0)
    {
        ErrorExit(1000, "Error 0x%08X loading/starting pspdecrypt.prx.\n", mod);
    }

    if (get_registry_value("/CONFIG/SYSTEM/XMB/THEME", "custom_theme_mode", &theme))
    {    
        if (theme != 0)
        {
        	ErrorExit(1000, "Your psp has a custom theme set.\n"
        					"Turn the theme off before running this program.\n");
        }
    }

    memset(flash_table, 0, sizeof(flash_table));
    memset(flash_table_size, 0, sizeof(flash_table_size));

    g_dataOut = malloc64(SMALL_BUFFER_SIZE);
    g_dataOut2 = malloc64(SMALL_BUFFER_SIZE);

    if (!g_dataOut || !g_dataOut2)
    {
        ErrorExit(1000, "There is not enough RAM memory.\n");
    }

    PSAR_BUFFER_SIZE = (28*1024*1024);
    g_dataPSAR = malloc64(PSAR_BUFFER_SIZE);

    if (!g_dataPSAR)
    {
        PSAR_BUFFER_SIZE = 8*1024*1024;
        g_dataPSAR = malloc64(PSAR_BUFFER_SIZE);
    }

    if (!g_dataPSAR)
    {
        ErrorExit(1000, "There is not enough RAM memory.\n");
    }

    int tt = vlfGuiAddText(0, 0, "DC10 ARK-5");
    int tp = vlfGuiAddPictureResource("update_plugin", "tex_update_icon", 0, 0);
    //int tp = vlfGuiAddPictureFile("m33.tga", 0, 0);
    vlfGuiChangeCharacterByButton('*', VLF_ENTER);
    begin_install_text = vlfGuiAddText(110, 118, "Press * to begin the installation");

    vlfGuiSetTitleBar(tt, tp, 1, 0);
    vlfGuiBottomDialog(VLF_DI_CANCEL, -1, 1, 0, VLF_DEFAULT, OnCancelInstall);
    vlfGuiAddEventHandler(PSP_CTRL_ENTER, 0, OnInstallBegin, NULL);

    g_running = 1;

    while (g_running)
    {
        vlfGuiDrawFrame();
    }

    if (error_msg[0])
    {
        if (install_thid >= 0)
        {
        	sceKernelDeleteThread(install_thid);
        	install_thid = -1;
        }
        
        vlfGuiMessageDialog(error_msg, VLF_MD_TYPE_ERROR | VLF_MD_BUTTONS_NONE);
        sceKernelDelayThread(1000*1000);
    }

    sceKernelExitGame();

    return 0;
}
