// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
typedef unsigned __int128 u128; typedef __int128 i128;
static uint64_t seed=88172645463325252ull;
static uint64_t rnd(void){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
static void p128(const char*n,u128 v){printf("%s %016lx%016lx\n",n,(uint64_t)(v>>64),(uint64_t)v);}
#define OPS(T,F,N) __attribute__((noinline)) void N(T a,T b){ \
 printf(#T" " F" " F" :",a,b); \
 printf(F" " F" " F" ",(T)(a+b),(T)(a-b),(T)(a*b)); \
 if(b!=0 && b!=(T)-1) printf(F" " F" ",(T)(a/b),(T)(a%b)); \
 printf(F" " F" " F" " F" ",(T)(a&b),(T)(a|b),(T)(a^b),(T)~a); \
 int s=b&(sizeof(T)*8-1); \
 printf(F" " F" ",(T)(a<<s),(T)(a>>s)); \
 printf(F" " F" " F" " F" ",(T)(a/7),(T)(a%10),(T)(a*13),(T)(a/8)); \
 printf("%d%d%d%d%d%d\n",a<b,a<=b,a>b,a>=b,a==b,a!=b);}
OPS(int8_t,"%d",s8) OPS(uint8_t,"%u",u8) OPS(int16_t,"%d",s16) OPS(uint16_t,"%u",u16)
OPS(int32_t,"%d",s32) OPS(uint32_t,"%u",u32) OPS(int64_t,"%ld",s64) OPS(uint64_t,"%lu",u64)
__attribute__((noinline)) void w(u128 a,u128 b){
 p128("a",a);p128("+",a+b);p128("-",a-b);p128("*",a*b);if(b){p128("/",a/b);p128("%",a%b);p128("s/",(i128)a/(i128)b);p128("s%",(i128)a%(i128)b);}
 int s=b&127;p128("<<",a<<s);p128(">>",a>>s);p128("s>>",(i128)a>>s);p128("c",a<<65|a>>3);p128("sc",(i128)a>>70);
 printf("%d%d%d%d%d%d %d%d\n",a<b,a<=b,a>b,a>=b,a==b,a!=b,(i128)a<(i128)b,(i128)a>=(i128)b);
 printf("%g %g %g\n",(double)a,(double)(i128)a,(double)(float)(i128)b);
}
__attribute__((noinline)) int sw(int x){switch(x){case 0:return 5;case 1:return 7;case 2:return 1;case 3:return x*3;case 5:return 11;case 6:return 2;case 900:return 9;case -7:return 77;case 1000000:return 3;}return -1;}
__attribute__((noinline)) long sparse(long x){switch(x){case 1:return 5;case 100000:return 7;case -5000000000l:return 1;case 70000000000l:return 2;}return 0;}
struct bf{unsigned a:3;int b:5;unsigned long c:33;int d:1;};
__attribute__((noinline)) void bits(struct bf*f,int i){f->a+=i;f->b-=i;f->c=f->c*3+i;f->d^=1;printf("%u %d %lu %d\n",f->a,f->b,(unsigned long)f->c,f->d);}
int main(void){
 for(int i=0;i<40;i++){uint64_t a=rnd(),b=rnd(); if(i%5==0)b=a; if(i%7==0)b>>=60;
  s8(a,b);u8(a,b);s16(a,b);u16(a,b);s32(a,b);u32(a,b);s64(a,b);u64(a,b);w(((u128)a<<64)|b,((u128)(i%3?0:rnd())<<64)|(b>>(i&31)));
  printf("%d %d %d %d %d\n",__builtin_popcountll(a),__builtin_clzll(a|1),__builtin_ctzll(a|1ull<<63),__builtin_clz((unsigned)b|1),__builtin_ctz((unsigned)b|1u<<31));
  printf("%lx %x %x\n",__builtin_bswap64(a),__builtin_bswap32(a),__builtin_bswap16(a));
  int o;long ol;unsigned uo;printf("%d",__builtin_sadd_overflow((int)a,(int)b,&o));printf(" %d",o);printf(" %d",__builtin_smul_overflow((int)a,(int)b,&o));printf(" %d",__builtin_smull_overflow((long)a>>(i&31),(long)b>>33,&ol));printf(" %ld %d\n",ol,__builtin_usub_overflow((unsigned)a,(unsigned)b,&uo));
 }
 int xs[]={0,1,2,3,4,5,6,7,900,-7,1000000,-1};for(int i=0;i<12;i++)printf("%d ",sw(xs[i]));
 long ys[]={1,100000,-5000000000l,70000000000l,3};for(int i=0;i<5;i++)printf("%ld ",sparse(ys[i]));puts("");
 struct bf f={1,2,3,0};for(int i=0;i<10;i++)bits(&f,i);
}
