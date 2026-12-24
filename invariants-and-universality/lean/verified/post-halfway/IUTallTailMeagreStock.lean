import IUTallTailPrefixesStock

namespace InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity
open Set Filter Function Topology TopologicalSpace MeasureTheory
open Submeasure
open scoped Classical Topology
noncomputable section

def negateTail (S : Set ℕ) : TailBits S ≃ₜ TailBits S where
  toFun x := fun i=> !x i
  invFun x := fun i=> !x i
  left_inv _ := funext fun _=>Bool.not_not _
  right_inv _ := funext fun _=>Bool.not_not _
  continuous_toFun := continuous_pi fun i=>(continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i=>(continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)

theorem tall_tail_classes_meagre (M : ExhaustionMass) (S : Set ℕ) (hS : ¬M.Exh S)
    (I : BorelNatIdeal) (hI : ∀ s : Set ℕ,I.small s ↔ M.Exh s) (a : TailBits S) :
    IsMeagre {x | M.Exh (tailDiff S a x)} := by
  let : PolishSpace Bool := PolishSpace.mk
  let A : Set (TailBits S) := {x | M.Exh (tailDiff S a x)}
  have mA : MeasurableSet A := by
    show MeasurableSet A
    rw [show A=(fun x=>(tailRoster S a,tailRoster S x)) ⁻¹' {p | IdealHead I p.1 p.2} by
      ext x
      exact (hI _).symm.trans (tailRoster_exact I S a x).symm]
    exact (idealHead_borel I).preimage (measurable_const.prodMk (tailRoster_measurable S))
  by_contra hA
  obtain ⟨V,oV,hV⟩ := mA.baireMeasurableSet.residualEq_isOpen
  have nV : V.Nonempty := by
    by_contra h
    have he : V=∅ := not_nonempty_iff_eq_empty.mp h
    apply hA
    change Aᶜ∈residual _
    exact (eventuallyEqSet_iff.mp hV).mono (fun x hx hxA=>notMem_empty x (he ▸ hx.mp hxA))
  let C : Set (TailBits S) := {x | x∈A ↔ x∈V}
  have rC : C∈residual _ := eventuallyEqSet_iff.mp hV
  obtain ⟨D,rD,hDC,hD⟩ := residual_flipWord_core M rC
  obtain ⟨c,hc⟩ := nV
  obtain ⟨N,hN⟩ := exists_tailPrefix_subset c oV hc
  have rA : A∈residual _ := by
    apply mem_of_superset rD
    intro x hx
    obtain ⟨L,hL⟩ := bitPatch_is_flipWord M x c N
    have hP : flipWord M L • x∈V := hN (hL ▸ bitPatch_mem_tailPrefix x c N)
    have hP' : flipWord M L • x∈A := (hDC (hD L x hx)).mpr hP
    obtain ⟨g,hg⟩ := (tailDiff_orbit M S a (flipWord M L • x)).mp hP'
    apply (tailDiff_orbit M S a x).mpr
    exact ⟨(flipWord M L)⁻¹*g,by rw [mul_smul,hg,inv_smul_smul]⟩
  let e := negateTail S
  have rr : e ⁻¹' A ∈ residual (TailBits S) :=
    (tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually rA
  let : Nonempty (TailBits S) := ⟨fun _=>false⟩
  obtain ⟨x,hx,hnx⟩ := (dense_of_mem_residual (inter_mem rA rr)).nonempty
  obtain ⟨g,hg⟩ := (tailDiff_orbit M S a x).mp hx
  obtain ⟨k,hk⟩ := (tailDiff_orbit M S a (e x)).mp hnx
  have he : tailDiff S x (e x)=S := by
    ext i
    constructor
    · exact fun ⟨h,_⟩=>h
    · intro h
      exact ⟨h,by
        change x ⟨i,h⟩ ≠ !x ⟨i,h⟩
        cases x ⟨i,h⟩ <;> simp⟩
  apply hS
  rw [←he,tailDiff_orbit]
  refine ⟨k*g⁻¹,?_⟩
  calc
    (k*g⁻¹) • x = (k*g⁻¹) • (g • a) := congrArg (fun t : TailBits S=>(k*g⁻¹) • t) hg.symm
    _ = k • a := by rw [mul_smul,inv_smul_smul]
    _ = e x := hk

end
end InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity

#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.tall_tail_classes_meagre
