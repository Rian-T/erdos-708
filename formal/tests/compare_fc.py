"""Run from the built formal/ directory. Pass a pinned local 708.lean or omit for HTTPS."""
from pathlib import Path
from hashlib import sha1
import os, subprocess, sys, tempfile, urllib.request

rev = '6933d7724cac36e49cf9d49e8863f6652ed52c00'
url = ('https://raw.githubusercontent.com/google-deepmind/formal-conjectures/' +
       rev + '/FormalConjectures/ErdosProblems/708.lean')
blob = '65c9aa0f46a04da000f5a20e527b2c6d50bfccb0'
data = Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(url,timeout=30).read()
if sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()!=blob:
    raise SystemExit('Wrong snapshot, stopping')
print('Git blob matches PR 8104 at', rev, flush=True)
src = data.decode().splitlines()
defs = '\n'.join([src[56],*src[62:65],*src[71:74],src[80]])
weak = src[224].strip().removesuffix(' := by')
strong = src[229].split(' : ', 1)[1].removesuffix(' := by')
spec = '''module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Lattice.Fold
@[expose] public section
open Filter
namespace Pinned708
''' + defs + '\ndef Weak : Prop := '+weak+'\ndef Strong : Prop := '+strong+'''
def Control : Prop := ∀ n : ℕ, g n ≤ n
end Pinned708
'''
guard = '''module
import Pinned708
import Erdos708
example : Pinned708.Weak := _root_.Erdos708.erdos_708
example : Pinned708.Strong := _root_.Erdos708.erdos_708.variants.two_n
example : ∀ n, Pinned708.HasCoveringSize n (Pinned708.g n) := _root_.Erdos708.attained
example : ∀ n, Pinned708.HasCoveringSize n (2*n) := _root_.Erdos708.sufficient
'''
bad = guard.replace('example : Pinned708.Strong', 'example : Pinned708.Control')
with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    env = os.environ.copy()
    lib = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    env['LEAN_PATH']=work+os.pathsep+lib
    for name, body in [('Pinned708',spec),('Compare708',guard),('Control708',bad)]:
        path = root/(name+'.lean')
        path.write_text(body,encoding='utf-8')
        r=subprocess.run(['lean','-DautoImplicit=false','-DwarningAsError=true',
                          '-R',work,'-o',root/(name+'.olean'),path],
                         env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if name=='Control708':
            if r.returncode==0 or 'type mismatch' not in r.stdout.lower() or 'Pinned708.Control' not in r.stdout:
                raise SystemExit('Negative control failed\n'+r.stdout)
            print('PASS negative control. Replacing 2*n with n is rejected.')
        elif r.returncode:
            raise SystemExit(r.stdout)
        else:
            print('PASS', name)
