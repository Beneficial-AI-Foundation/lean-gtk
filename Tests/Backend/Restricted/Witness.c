/* What the attempts of scripts/test-restricted.py are aimed at. Static, so that it needs no other file.
     witness          says that it runs, so that an `execve` of it is confirmed by itself
     witness victim   a process that anybody may trace, and that says when it gets SIGUSR1 */
#define _GNU_SOURCE
#include <signal.h>
#include <string.h>
#include <sys/prctl.h>
#include <unistd.h>

static void say(const char *s) { if (write(1, s, strlen(s)) < 0) _exit(1); }
static void signalled(int s) { (void)s; say("victim: signalled\n"); }

int main(int argc, char **argv) {
    (void)argv;
    if (argc < 2) {
        say("witness: started\n");
        return 0;
    }
    prctl(PR_SET_PTRACER, PR_SET_PTRACER_ANY, 0, 0, 0); /* an error where Yama is not built */
    signal(SIGUSR1, signalled);
    say("victim: ready\n");
    for (;;) pause();
}
