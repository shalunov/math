import OldFaceLabels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M) {a b c t : ZFSet.{u}}
    (v : Levels M l a b c t) (D : FirstStages M a c t) {G : Set D.full.Conditions}

include B W v in
/-- The original preparation may have size above c. The lift uses the
chain bound on its product with the finite Cohen forcing, the old sequence
index, and the right projection of the same filter. -/
theorem m3_transfer (g : Generic D.full G) :
    FourTransfer (extension D.prep (D.m3.left G)) (extension D.full G) c := by
  obtain ⟨_,p,q⟩ := v.steps B
  have k := q.square B
  have r := k.self B
  have size : AtMost M c (quads c) :=
    r.times B (r.times B (r.times B r k) k) k
  have bound := first_chain B v D
  have ch : Chain D.full c :=
    ⟨bound.ranked,fun X m x => (AtMost.up B (AtMost.up B
      (X := X) ⟨m,bound.limit _ m x⟩ p) q).2⟩
  obtain ⟨_,_,_,_,_,_,s,F,m,f,_⟩ := prep_arithmetic B v D g
  have cl : ClosedIn D.prep := by
    refine ⟨B.prep_rank v D.m2,?_⟩
    intro Z z d
    obtain ⟨p,_,h⟩ := prep_fusion B v D.m2 z d
    exact ⟨p,h⟩
  obtain ⟨L,j⟩ := old_tables B W D.m3 g D.add cl k size ch
    (q.cohen_size B D.add) s ⟨F,m,f⟩
  exact ⟨prep_universal B v D g,L,j,fun _ a => j.transfer_four (generic_space B.axioms g)
    (D.m3.left_models B W g) (stock_in_extension D.full g B.axioms.basic q.mem) a⟩

include B W v in
theorem m3_old_labels (g : Generic D.full G) :
    let U := extension D.prep (D.m3.left G)
    let N := extension D.full G
    (∃ A, FourLabelsIn U N c A) ∧ UniversalFour N c := by
  have lift := m3_transfer B W v D g
  exact ⟨lift.host,lift.universal (D.m3.left_models B W g)⟩

include B W v in
theorem m3_named_labels (g : Generic D.full G) :
    ∃ τ ∈ M, HereditaryName D.full τ ∧
      FourLabelsIn (extension D.prep (D.m3.left G)) (extension D.full G) c (val D.full G τ) := by
  obtain ⟨A,u⟩ := (m3_transfer B W v D g).host
  obtain ⟨τ,m,h,e⟩ := (mem_extension D.full G A).mp u.1
  exact ⟨τ,m,h,e.symm ▸ u⟩

end IU1634.Internal
