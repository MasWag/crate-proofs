#!/usr/bin/env python3.11
"""Finite native release/adaptation/scalar observations, separate from proof."""
import subprocess
from pathlib import Path
r=Path(__file__).resolve().parents[1]; work=r/'.work/native-differential';work.mkdir(exist_ok=True)
for name,src in [('adler_release',r/'.work/source/src/lib.rs'),('adler_adapted',r/'.work/adapted/lib.rs')]:
 subprocess.run(['rustc','--edition=2015','--crate-name',name,'--crate-type','rlib','--cfg','feature="std"',str(src),'-o',str(work/('lib'+name+'.rlib'))],check=True)
exe=work/'differential'
subprocess.run(['rustc','--edition=2018','--test',str(r/'verification/native/differential.rs'),'--extern','adler_release='+str(work/'libadler_release.rlib'),'--extern','adler_adapted='+str(work/'libadler_adapted.rlib'),'-o',str(exe)],check=True)
subprocess.run([str(exe)],check=True)
