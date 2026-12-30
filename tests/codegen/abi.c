// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdio.h>
#include <stdarg.h>
#include <string.h>
#include <stdlib.h>
#include <alloca.h>
struct s1{int a;};struct s2{long a;double b;};struct s3{double x,y;};struct s4{int a,b,c;float d;};struct big{long v[9];};struct ch{char c[7];};struct ld{long double x;};struct mix{char a;struct s3 b;short c;};
#define N __attribute__((noinline))
N struct s1 f1(struct s1 a,int k){a.a+=k;return a;} N struct s2 f2(struct s2 a,struct s2 b){a.a+=b.a;a.b*=b.b;return a;}
N struct s3 f3(struct s3 a,struct s3 b){a.x+=b.y;a.y-=b.x;return a;} N struct s4 f4(struct s4 a){a.a++;a.b--;a.c*=2;a.d/=2;return a;}
N struct big f5(struct big b,int i,struct big c){b.v[i]+=c.v[8-i];return b;} N struct ch f6(struct ch c){c.c[3]^=c.c[1];return c;}
N struct ld f7(struct ld a){a.x*=1.5;return a;} N struct mix f8(int a,struct mix m,int b){m.a+=a;m.c+=b;m.b.y=a*b;return m;}
N __int128 i128(int a,int b,int c,int d,int e,__int128 x,long y,__int128 z){return x*y+z-a+b-c+d-e;}
N double va(const char*f,...){va_list ap,aq;va_start(ap,f);va_copy(aq,ap);double r=0;for(;*f;f++)switch(*f){case 'i':r+=va_arg(ap,int);break;case 'l':r+=va_arg(ap,long);break;case 'd':r+=va_arg(ap,double);break;case 'L':r+=va_arg(ap,long double);break;case 's':r+=strlen(va_arg(ap,char*));break;case 'b':{struct s2 t=va_arg(ap,struct s2);r+=t.a*t.b;break;}case 'B':{struct big t=va_arg(ap,struct big);r+=t.v[7];break;}}va_end(ap);r=r*1000+va_arg(aq,int);va_end(aq);return r;}
N long fib(int n){return n<2?n:fib(n-1)+fib(n-2);}
N int dyn(int n){int a[n];char*p=alloca(n*3+1);memset(p,'x',n*3);p[n*3]=0;for(int i=0;i<n;i++)a[i]=i*i;int s=0;for(int i=0;i<n;i++){char b[i+1];b[i]=i;s+=a[i]+b[i]+p[i];printf("%d%d%d%d%d%d%d%d ",i,i+1,i+2,i+3,i+4,i+5,i+6,i+7);}printf("%s\n",p);return s;}
N int over(void){_Alignas(64) char b[100];_Alignas(128) int z;memset(b,1,100);z=((unsigned long)b&63)+((unsigned long)&z&127);return z+b[50];}
_Thread_local int tls=5;static _Thread_local long tls2=7;extern _Thread_local int errno_like;_Thread_local int errno_like;
N int tl(int k){tls+=k;tls2*=k;errno_like=k;return tls+tls2+errno_like;}
typedef int (*fp)(int);N int a1(int x){return x+1;}N int a2(int x){return x*2;}static fp tab[]={a1,a2,a1};
N int cmp(const void*a,const void*b){return *(int*)a-*(int*)b;}
N int go(int n){static void*l[]={&&a,&&b,&&c};int r=0;goto *l[n%3];a:r+=1;b:r+=10;c:r+=100;if(n>5){n-=4;goto *l[n%3];}return r;}
const char*names[]={"alpha","beta","gamma"};static int zero[1000];int init[5]={1,2,3};static struct{char a;int*p;short b;const char*n;}cst={1,&init[2],3,"hello"};
int main(){struct s1 a={3};printf("%d\n",f1(a,4).a);struct s2 b={3,2.5},c={5,1.5};b=f2(b,c);printf("%ld %g\n",b.a,b.b);struct s3 d={1,2},e={3,4};d=f3(d,e);printf("%g %g\n",d.x,d.y);
struct s4 g={1,2,3,4};g=f4(g);printf("%d %d %d %g\n",g.a,g.b,g.c,g.d);struct big h,i;for(int k=0;k<9;k++)h.v[k]=k,i.v[k]=k*100;h=f5(h,2,i);printf("%ld %ld\n",h.v[2],h.v[8]);
struct ch j={"abcdef"};j=f6(j);printf("%d\n",j.c[3]);struct ld l={3.25};printf("%Lg\n",f7(l).x);struct mix m={1,{2,3},4};m=f8(5,m,6);printf("%d %g %g %d\n",m.a,m.b.x,m.b.y,m.c);
__int128 z=i128(1,2,3,4,5,((__int128)7<<70)+9,11,-13);printf("%lx %lx\n",(long)(z>>64),(long)z);
printf("%g\n",va("iiiiiiidddddddddlLsbBi",1,2,3,4,5,6,7,1.,2.,3.,4.,5.,6.,7.,8.,9.,10l,2.5L,"four",b,h,3));
printf("%ld %d %d %d %d\n",fib(20),dyn(5),over(),tl(3),tl(4));for(int k=0;k<3;k++)printf("%d ",tab[k](10));
int q[20];srand(3);for(int k=0;k<20;k++)q[k]=rand()%100;qsort(q,20,4,cmp);for(int k=0;k<20;k++)printf("%d ",q[k]);for(int k=0;k<12;k++)printf("%d ",go(k));
zero[5]=3;printf("%s %d %d %d %d %s\n",names[1],zero[5]+zero[6],init[1],*cst.p,cst.b,cst.n);
double md[4][4],mr=0;for(int x=0;x<4;x++)for(int y=0;y<4;y++)md[x][y]=x*y+.5;for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int k=0;k<4;k++)mr+=md[x][k]*md[k][y];printf("%g\n",mr);
char buf[300];memset(buf,7,300);memcpy(buf+3,buf+100,150);memmove(buf+1,buf,200);int s=0;for(int k=0;k<300;k++)s+=buf[k]*k;printf("%d\n",s);return s&15;}
