from pathlib import Path
alpha='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/'
def enc(x):
 assert 0<=x<4096
 return alpha[x//64]+alpha[x%64]
def chunks(s):
 return '#['+',\n'.join('"'+s[i:i+20000]+'"' for i in range(0,len(s),20000))+']'
def rs(n):
 a=[int(x) for x in Path('abs'+n+'.txt').read_text().split()]
 return ''.join(enc(0 if x==-100000 else x+64) for x in a)
w=[int(x) for x in Path('abswitness.txt').read_text().split()]
with open('AbsoluteData.lean','w') as f:
 for n in ('root','bag'):
  f.write('def '+n+'Bytes : Array String := '+chunks(rs(n))+'\n')
 f.write('def witnessBytes : Array String := '+chunks(''.join(map(enc,w)))+'\n')

