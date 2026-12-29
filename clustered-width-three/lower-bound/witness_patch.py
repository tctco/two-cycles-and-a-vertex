from pathlib import Path
p=Path('end');s=p.read_text();i=s.index('def parCheck');j=s.index('theorem par_check_all',i)
pre='\n'.join('def '+name+' : Array ByteArray := #[\n'+',\n'.join('  "'+line+'".toUTF8' for line in Path(fname).read_text().splitlines())+'\n]\n' for name,fname in [('parWit','par-wit.txt'),('introWit','intro-wit.txt')])
pre+='''def nibble (b : UInt8) : Nat := if b.toNat ≤ 57 then b.toNat - 48 else b.toNat - 87
def decodeWitness (a : Array ByteArray) (i pos : Nat) : Fin 234 :=
  let b := a[i]!
  ⟨(16 * nibble b[2*pos]! + nibble b[2*pos+1]!) % 234, Nat.mod_lt _ (by decide)⟩
def witnessed (r : Row) (w : Fin 234) : Prop := good r ∨ rowLe (cert w) (cached (floorEmpty r))
instance (r : Row) (w : Fin 234) : Decidable (witnessed r w) := by unfold witnessed; infer_instance
theorem witness_sound {r : Row} {w : Fin 234} (h : witnessed r w) : Covered r := by
  cases h with
  | inl g => exact Or.inl g
  | inr h =>
    apply Or.inr
    exact List.any_eq_true.mpr ⟨w, mem_indices w, decide_eq_true h⟩
def parCheck (i : Fin 234) : Bool :=
  (indices.take (cutoff (parThresh i))).all (fun j => decide (witnessed (parallel (cert i) (cert j)) (decodeWitness parWit i.val j.val)))
'''
s=s[:i]+pre+s[j:]
s=s.replace('exact of_decide_eq_true (List.all_eq_true.mp hh j (mem_prefix j _ h))','exact witness_sound (of_decide_eq_true (List.all_eq_true.mp hh j (mem_prefix j _ h)))')
i=s.index('def introCheck');j=s.index('theorem intro_check_all',i)
s=s[:i]+'''def introOffset (i j : Fin 234) : Nat := (indices.take j.val).foldl (fun n l => n + cutoff (introThresh i l)) 0
def introCheck (i : Fin 234) : Bool :=
  (indices.take (cutoff (52 - p0 i))).all (fun j =>
    let offset := introOffset i j
    (indices.take (cutoff (introThresh i j))).all (fun k => decide (witnessed (introduce (cert i) (cert j) (cert k)) (decodeWitness introWit i.val (offset+k.val)))))
'''+s[j:]
s=s.replace('exact of_decide_eq_true (List.all_eq_true.mp h2 k (mem_prefix k _ hk))','exact witness_sound (of_decide_eq_true (List.all_eq_true.mp h2 k (mem_prefix k _ hk)))')
Path('end.witness').write_text(s)
