/* -*- mode: c; c-basic-offset: 2 -*- */

#define NOGDI
#define NOUSER
#define _INC_MMSYSTEM
typedef struct tagMSG *LPMSG;

#include <winsock2.h>
#include <ws2tcpip.h>

#undef VOID

static void setdown() {
}

#define vmfail(s) {                                                     \
    fprintf(stderr, "vm primop/value %s is not available on your platform, aborting.", s); \
    abort(); }

#define _ADDSOCK(sock) { sockets[sock] = 1; }

enum {
  O_DIRECTORY,
  O_NOCTTY,
  O_NONBLOCK,
  O_SYNC,
  FD_CLOEXEC,
  F_DUPFD,
  F_GETFD,
  F_SETFD,
  F_GETFL,
  F_SETFL,
  F_GETOWN,
  F_SETOWN,
  F_GETLK,
  F_SETLK,
  F_SETLKW,
  F_RDLCK,
  F_UNLCK,
  F_WRLCK,

  S_IFLNK,
  S_IFSOCK,
  EDQUOT,
  ESTALE
};


int
fcntl(int fd, int cmd, intptr_t arg)
{
  switch (cmd) {
  case F_DUPFD:   vmfail("F_DUPFD"); break;
  case F_GETFD:   vmfail("F_GETFD"); break;
  case F_SETFD:   vmfail("F_SETFD"); break;
  case F_GETFL:   return 0; // FIXME: this is a blatant lie
  case F_SETFL: {
    unsigned long mode = arg & O_NONBLOCK ? 1 : 0;
    return ioctlsocket(fd, FIONBIO, &mode);
  }
  case F_GETOWN:  vmfail("F_GETOWN"); break;
  case F_SETOWN:  vmfail("F_SETOWN"); break;
  case F_GETLK:   vmfail("F_GETLK"); break;
  case F_SETLK:   vmfail("F_SETLK"); break;
  case F_SETLKW:  vmfail("F_SETLKW"); break;
  case F_RDLCK:   vmfail("F_RDLCK"); break;
  case F_UNLCK:   vmfail("F_UNLCK"); break;
  case F_WRLCK:   vmfail("F_WRLCK"); break;
  }

  return -1;
}

static WSADATA wsa;

/* win32 sockets are not ports, so you cannot write() to them */
#define MAX_SOCKETS (1<<15)
static unsigned char sockets[MAX_SOCKETS] = {0};
#define issocket(fd) ((fd) < MAX_SOCKETS && sockets[(fd)])

/* WSA errno doesn't map nicely to normal errno numbers
   some numbers match, while others don't
   usually, it adds 10000 to unix errors, but with exception on EWOULDBLOCK
   on unix EWOULDBLOCK = EAGAIN
   on WSA EWOULDBLOCK gets its own error number
   this function maps WSA arbitrary error numbers to errno values.

   i only map EWOULDBLOCK and EALREADY, as only those get really used.
*/
void
w32_update_errno(void)
{
  switch (WSAGetLastError()) {
  case WSAEWOULDBLOCK: errno = EWOULDBLOCK; break;
  case WSAEALREADY:    errno = EALREADY; break;
  }
}

int
w32write(int fd, char* buf, size_t n)
{
  if (issocket(fd))
    return send(fd, buf, n, 0);

  return write(fd, buf, n);
}

int
w32read(int fd, char* buf, size_t n)
{
  if (issocket(fd))
    return recv(fd, buf, n, 0);

  return read(fd, buf, n);
}

int
w32close(int fd)
{
  if (issocket(fd)) {
    sockets[fd] = 0;
    return closesocket(fd);
  }

  return close(fd);
}

/*
  this is almost the same as unixs' do_poll, though every time a real fd (not a socket)
  is passed, it gets immediately returned, as if it was ready for reading/writing.
  this is not ideal.
*/

static word
do_poll(word a, word b, word c)
{
  fd_set rs, ws, es;
  word *cur;
  hval r1, r2;
  int nfds = 1;
  struct timeval tv;
  int res;
  FD_ZERO(&rs); FD_ZERO(&ws); FD_ZERO(&es);
  for (cur = (word *)a; (word)cur != INULL; cur = (word *)cur[2]) {
    int fd = immval(G(cur[1], 1));
    if (!issocket(fd))
      return cons(G(cur[1], 1), F(1));
    FD_SET(fd, &rs);
    FD_SET(fd, &es);
    if (fd >= nfds)
      nfds = fd + 1;
  }
  for (cur = (word *)b; (word)cur != INULL; cur = (word *)cur[2]) {
    int fd = immval(G(cur[1], 1));
    if (!issocket(fd))
      return cons(G(cur[1], 1), F(2));
    FD_SET(fd, &ws);
    FD_SET(fd, &es);
    if (fd >= nfds)
      nfds = fd + 1;
  }
  if (c == IFALSE) {
    res = select(nfds, &rs, &ws, &es, NULL);
  } else {
    hval ms = immval(c);
    tv.tv_sec = ms/1000;
    tv.tv_usec = (ms%1000)*1000;
    res = select(nfds, &rs, &ws, &es, &tv);
  }
  if (res < 1) {
    r1 = IFALSE; r2 = BOOL(res < 0); /* 0 = timeout, otherwise error or signal */
  } else {
    int fd; /* something active, wake the first thing */
    for (fd = 0; ; ++fd) {
      if (FD_ISSET(fd, &rs)) {
        r1 = make_immediate(fd, TPORT); r2 = F(1); break;
      } else if (FD_ISSET(fd, &ws)) {
        r1 = make_immediate(fd, TPORT); r2 = F(2); break;
      } else if (FD_ISSET(fd, &es)) {
        r1 = make_immediate(fd, TPORT); r2 = F(3); break;
      }
    }
  }
  return cons(r1, r2);
}

static void
_setup(void)
{
  WSAStartup(MAKEWORD(2, 2), &wsa);
}
