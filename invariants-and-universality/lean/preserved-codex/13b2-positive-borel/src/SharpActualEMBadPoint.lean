import SharpActualEMLocalIff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Read the rank graph only at the specified successor input. -/
private def emBadSucc (V : ZFCModel.{0}) (R i c : V.obj) : Prop :=
  ∃ b q u, b = V.succ c ∧ u = V.succ i ∧ V.mem b i ∧ V.atPair R b q ∧ ¬ V.mem q u

private theorem emBadSuccDef (r i c : Nat) :
    sharpEMUniform (fun M s => emBadSucc M (s r) (s i) (s c)) := by
  unfold emBadSucc
  repeat first | apply sharpEMUniform.succEq | apply sharpEMUniform.atom
               | apply sharpEMUniform.atPair | apply sharpEMUniform.neg
               | apply sharpEMUniform.both | apply sharpEMUniform.some

private theorem emBadSuccIff {v R i : V.obj} (rm : V.Map R v (V.succ v)) (iv : V.sub i v)
    (c : V.obj) :
    emBadSucc V R i c ↔ V.mem (V.succ c) i ∧ ¬ V.mem (V.app R (V.succ c)) (V.succ i) := by
  constructor
  · rintro ⟨_,q,_,rfl,rfl,bi,bq,no⟩
    exact ⟨bi,fun yes => no (map_at rm bq ▸ yes)⟩
  · rintro ⟨bi,no⟩
    exact ⟨_,_,_,rfl,rfl,bi,(rm.2 _ (iv _ bi)).2,no⟩

/-- The failing heights form an actual set in V. The word predicate
and the bounded rank graph are the only tests needed for separation. -/
theorem sharp_actual_em_bad_point (G : SharpEMDecoder V) {A w k v W Q T R : V.obj}
    (ok : V.Ordinal k) (ov : V.Ordinal v) (kv : V.mem k v)
    (ranks : SharpEMLocalRanks G A v W Q T R) :
    ∃ N, (∀ i, V.mem i N ↔ V.mem i k ∧ sharpEMWordPoint V A w i ∧
      ∃ c, V.mem (V.succ c) i ∧ ¬ V.mem (V.app R (V.succ c)) (V.succ i)) ∧
      (N ≠ V.empty → ∃ i, V.mem i N ∧ ∀ r, V.mem r i → ¬ V.mem r N) := by
  have test : sharpEMUniform (fun M s =>
      sharpEMWordPoint M (s 1) (s 2) (s 0) ∧ ∃ c, emBadSucc M (s 3) (s 0) c) :=
    (sharp_actual_em_uniform_word_point 1 2 0).both (sharpEMUniform.some (emBadSuccDef 4 1 0))
  obtain ⟨N,cut⟩ := V.cut k (push A (push w (V.env R)))
    (fun s => sharpEMWordPoint V (s 1) (s 2) (s 0) ∧ ∃ c, emBadSucc V (s 3) (s 0) c)
    (test.asDef V)
  change ∀ i, V.mem i N ↔ V.mem i k ∧ sharpEMWordPoint V A w i ∧ ∃ c, emBadSucc V R i c at cut
  refine ⟨N,fun i => (cut i).trans (and_congr_right fun ik => and_congr Iff.rfl ?_),
    V.laws.foundation N⟩
  exact exists_congr (emBadSuccIff ranks.graph (fun x xi => ov.1 _ kv _ (ok.1 _ ik x xi)))

/-- At any fixed height, the first offending successor is obtained by
separating its possible predecessors and applying internal Foundation. -/
theorem SharpEMLocalRanks.first_bad_successor {G : SharpEMDecoder V} {A v W Q T R i : V.obj}
    (ranks : SharpEMLocalRanks G A v W Q T R) (oi : V.Ordinal i) (iv : V.sub i v)
    (bad : ∃ c, V.mem (V.succ c) i ∧ ¬ V.mem (V.app R (V.succ c)) (V.succ i)) :
    ∃ c, V.mem (V.succ c) i ∧ ¬ V.mem (V.app R (V.succ c)) (V.succ i) ∧
      ∀ z, V.mem z c → V.mem (V.app R (V.succ z)) (V.succ i) := by
  obtain ⟨B,cut⟩ := V.cut i (push R (V.env i)) (fun s => emBadSucc V (s 1) (s 2) (s 0))
    ((emBadSuccDef 1 2 0).asDef V)
  change ∀ c, V.mem c B ↔ V.mem c i ∧ emBadSucc V R i c at cut
  have read (c) := emBadSuccIff ranks.graph iv c
  obtain ⟨d,di,no⟩ := bad
  have db := (cut d).mpr ⟨oi.1 _ di _ ((V.mem_succ _ _).mpr (.inr rfl)),(read d).mpr ⟨di,no⟩⟩
  obtain ⟨c,cb,least⟩ := V.laws.foundation B (nonempty_set db)
  obtain ⟨ci,h⟩ := (cut c).mp cb
  obtain ⟨si,miss⟩ := (read c).mp h
  refine ⟨c,si,miss,?_⟩
  intro z zc
  have oc := ord_mem oi ci
  have zi := oi.1 _ ci _ zc
  have sz : V.mem (V.succ z) i := (sharp_em_succ_le (ord_mem oi zi) oc zc).elim
    (fun e => e.symm ▸ ci) (oi.1 _ ci _)
  exact Classical.byContradiction fun fail =>
    least z zc ((cut z).mpr ⟨zi,(read z).mpr ⟨sz,fail⟩⟩)

/-- Minimize first the failing word height below k and then the
successor input at that height. Both minima include nonstandard indices. -/
theorem sharp_actual_em_first_bad_point (G : SharpEMDecoder V) {A w k v W Q T R : V.obj}
    (ok : V.Ordinal k) (ov : V.Ordinal v) (kv : V.mem k v)
    (ranks : SharpEMLocalRanks G A v W Q T R)
    (bad : ∃ i, V.mem i k ∧ sharpEMWordPoint V A w i ∧
      ∃ c, V.mem (V.succ c) i ∧ ¬ V.mem (V.app R (V.succ c)) (V.succ i)) :
    ∃ i c, V.mem i k ∧ sharpEMWordPoint V A w i ∧
      V.mem (V.succ c) i ∧ ¬ V.mem (V.app R (V.succ c)) (V.succ i) ∧
      (∀ r, V.mem r i → sharpEMWordPoint V A w r →
        ∀ z, V.mem (V.succ z) r → V.mem (V.app R (V.succ z)) (V.succ r)) ∧
      ∀ z, V.mem z c → V.mem (V.app R (V.succ z)) (V.succ i) := by
  obtain ⟨N,read,first⟩ := sharp_actual_em_bad_point G (w := w) ok ov kv ranks
  obtain ⟨j,hj⟩ := bad
  obtain ⟨i,hi,least⟩ := first (nonempty_set ((read j).mpr hj))
  obtain ⟨ik,pi,fail⟩ := (read i).mp hi
  obtain ⟨c,si,miss,prev⟩ := ranks.first_bad_successor (ord_mem ok ik)
    (ov.1 _ (ov.1 _ kv _ ik)) fail
  refine ⟨i,c,ik,pi,si,miss,?_,prev⟩
  intro r ri pr z zr
  exact Classical.byContradiction fun no =>
    least _ ri ((read r).mpr ⟨ok.1 _ ik _ ri,pr,z,zr,no⟩)

end IU13B2.Dyadic.InternalTree.Loom
