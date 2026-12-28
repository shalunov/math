import SharpMarkedPruneFormula
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

def sharpBPruneWitness : SharpBoundedFormula :=
  .someMem 5 (.someMem 10 ((sharpBAtPair 8 1 3).and
    ((sharpBNameEntry 7 8 1 0 6).and (sharpBTaggedRow 10 9 1 2 0))))

def sharpBPruneForward : SharpBoundedFormula :=
  .allMem 3 (.allMem 8 (.imp (sharpBAtPair 6 1 2)
    (.imp (sharpBNameEntry 5 6 1 0 3) sharpBPruneWitness)))

theorem sharp_bprune_forward_sat (M : Presentation O) {C J U p x y : V.obj}
    (pr : V.Product U U J) (stock : sharpNameStock (O := O) U)
    (xu : V.mem x U) (yu : V.mem y U) :
    sharpBPruneForward.sat V (push p (push x (push y
      (push M.carrier (push M.edges (push C (push J (V.env U)))))))) ↔
      IU11121.Forcing.Forward O (Triples O C) p x y := by
  let s := push p (push x (push y (push M.carrier (push M.edges (push C (push J (V.env U)))))))
  change sharpBPruneForward.sat V s ↔ _
  have wit (q a : V.obj) (au : V.mem a U) :
      sharpBPruneWitness.sat V (push a (push q s)) ↔
      ∃ r b, IU11121.Forcing.Refines O r q ∧ IU11121.Forcing.Entry O r b y ∧ Triples O C r a b := by
    unfold sharpBPruneWitness
    rw [SharpBoundedFormula.sat_someMem]
    refine exists_congr fun r => ?_
    rw [SharpBoundedFormula.sat_someMem]
    constructor
    · rintro ⟨rr,b,bu,h⟩
      rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,sharp_bat_pair_sat,
        sharp_bname_entry_sat M _ _ _ _ _ _ rfl rfl,sharp_btagged_row_sat _ _ _ _ _ _ pr au bu] at h
      obtain ⟨rq,e,t⟩ := h
      exact ⟨b,(M.edge r q).mp rq,e,(M.valid r).mp rr,t⟩
    · rintro ⟨b,rq,e,_,t⟩
      have bu := stock r b y yu e
      refine ⟨(M.valid r).mpr rq.1,b,bu,?_⟩
      rw [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat_and,sharp_bat_pair_sat,
        sharp_bname_entry_sat M _ _ _ _ _ _ rfl rfl,sharp_btagged_row_sat _ _ _ _ _ _ pr au bu]
      exact ⟨(M.edge r q).mpr rq,e,t⟩
  unfold sharpBPruneForward IU11121.Forcing.Forward
  change (∀ q, V.mem q M.carrier → ∀ a, V.mem a U →
    (sharpBAtPair 6 1 2).sat V (push a (push q s)) →
    (sharpBNameEntry 5 6 1 0 3).sat V (push a (push q s)) →
    sharpBPruneWitness.sat V (push a (push q s))) ↔ _
  simp only [sharp_bat_pair_sat]
  constructor
  · intro f q a rq e
    exact (wit q a (stock q a x xu e)).mp
      (f q ((M.valid q).mpr rq.1) a (stock q a x xu e) ((M.edge q p).mpr rq)
        ((sharp_bname_entry_sat M (push a (push q s)) 5 6 1 0 3 rfl rfl).mpr e))
  · intro f q _ a au rq e
    exact (wit q a au).mpr
      (f q a ((M.edge q p).mp rq)
        ((sharp_bname_entry_sat M (push a (push q s)) 5 6 1 0 3 rfl rfl).mp e))

end IU13B2.Dyadic.InternalTree.Loom
