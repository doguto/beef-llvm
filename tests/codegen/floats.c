// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdio.h>
#include <math.h>
#include <stdint.h>
#define F(T,P,N,S) __attribute__((noinline)) void N(T a,T b){printf(P" "P" "P" "P" "P" "P" ",a+b,a-b,a*b,a/b,-a,fmod##S(a,b)); \
 printf(P" "P" "P" "P" ",sqrt##S(a),fabs##S(a),floor##S(a),copysign##S(a,b)); \
 printf("%d%d%d%d%d%d%d ",a<b,a<=b,a>b,a>=b,a==b,a!=b,!(a<b)); \
 if(a>-1e9&&a<1e9)printf("%d %ld %d %d ",(int)a,(long)a,(int)(short)(a>-3e4&&a<3e4?a:1),(int)(signed char)(int)a); \
 if(a>=0&&a<1e19)printf("%u %lu %lu",(unsigned)(a<4e9?a:0),(unsigned long)a,(unsigned long)(a<1e18?a*10:a)); puts("");}
F(float,"%.9g",f32,f) F(double,"%.17g",f64,) F(long double,"%.21Lg",f80,l)
__attribute__((noinline)) void conv(long a,unsigned long b,int c,unsigned d,short e,unsigned char g){
 printf("%g %g %g %g %g %g\n",(float)a,(float)b,(float)c,(float)d,(float)e,(float)g);
 printf("%.17g %.17g %.17g %.17g %.17g %.17g\n",(double)a,(double)b,(double)c,(double)d,(double)e,(double)g);
 printf("%.21Lg %.21Lg %.21Lg %.21Lg %.21Lg %.21Lg\n",(long double)a,(long double)b,(long double)c,(long double)d,(long double)e,(long double)g);
}
__attribute__((noinline)) void q(__float128 a,__float128 b){printf("%.17g %.17g %.17g %.17g %d%d%d%d%d%d %ld %d\n",(double)(a+b),(double)(a-b),(double)(a*b),(double)(a/b),a<b,a<=b,a>b,a>=b,a==b,a!=b,(long)a,(int)b);}
__attribute__((noinline)) void h(_Float16 a,_Float16 b){printf("%g %g %g %g %d%d\n",(double)(a+b),(double)(a-b),(double)(a*b),(double)(a/b),a<b,a==b);}
__attribute__((noinline)) double many(double a,float b,int c,double d,long double e,float f,double g,double h,double i,double j,double k,int l,int m,int n,int o,int p,int q,long double r){return a+b*c+d*2+e*3+f*4+g*5+h*6+i*7+j*8+k*9+l*10+m*11+n*12+o*13+p*14+q*15+r;}
int main(){double v[]={0,-0.0,1,-1,1.5,2.25,-3.7,1e10,-1e-10,123456789.125,1e18,1.2e19,INFINITY,NAN,3e-320,0.1};
 for(int i=0;i<16;i++)for(int j=0;j<16;j+=1){f64(v[i],v[j]);f32(v[i],v[j]);if(v[i]==v[i]&&v[j]==v[j])f80(v[i],v[j]);if(fabs(v[i])<1e15&&fabs(v[j])<1e9)q(v[i],v[j]);h(v[i],v[j]);}
 long w[]={0,1,-1,123456789012345,INT64_MIN,INT64_MAX,0x7fffffffffffff80,0x100000080,-12345678901};
 for(int i=0;i<9;i++)conv(w[i],w[i],w[i],w[i],w[i],w[i]);
 printf("%.17g\n",many(1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18.5L));
}
