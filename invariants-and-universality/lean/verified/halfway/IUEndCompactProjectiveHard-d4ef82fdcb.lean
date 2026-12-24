import IUEndCompactProjectiveUpper

open Set Function Ordinal MeasureTheory Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter1
open InvariantsUniversality.Chapter4.Interval
noncomputable section
universe u

def EndCompactRequestHard (T : Set EndCompactBankSpace) : Prop :=
  ∀ S : Set EndCompactBaire,EndCompactPiTwo S →
    ∃ f : EndCompactBaire→EndCompactBankSpace,Continuous f ∧ S=f⁻¹' T

def EndCompactRequestComplete (T : Set EndCompactBankSpace) : Prop :=
  EndCompactPiTwo T ∧ EndCompactRequestHard T

theorem endCompact_hard_on_binary_reals
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (le : ell≤a) (pos : 0<ell)
    (drop : tail a ell<a) (first : ∀ s<ell,tail a s=a)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    {S : Set EndCompactReal} (hS : EndCompactPiTwo S) :
    ∃ f : EndCompactReal→EndCompactBankSpace,Continuous f ∧
      S=f⁻¹' {U | endCompactResidual a L ell r (endCompactFullBank endCompactUniversalQ) U=a} := by
  have wc (b : Ordinal.{u}) (h : b<ell) : ∃ n,b≤r n := by
    obtain ⟨n,hn⟩ := cof b h
    exact ⟨n,hn.le⟩
  obtain ⟨B,hB,eq⟩ := endCompact_sigmaTwo_binaryWitness hS
  obtain ⟨C0,hC0,C0eq⟩ := endCompact_analytic_closed_projection hB
  let d (t : EndCompactBranch×EndCompactBaire) :=
    (endCompactBranchPair t.1,t.2)
  have dl : Continuous (fun p : EndCompactBranch×EndCompactBaire=>fun k=>(p.1 k).1) :=
    continuous_pi fun k=>continuous_fst.comp ((continuous_apply k).comp continuous_fst)
  have dr : Continuous (fun p : EndCompactBranch×EndCompactBaire=>fun k=>(p.1 k).2) :=
    continuous_pi fun k=>continuous_snd.comp ((continuous_apply k).comp continuous_fst)
  have dc : Continuous d := (dl.prodMk dr).prodMk continuous_snd
  let C := d ⁻¹' C0
  have hC : IsClosed C := hC0.preimage dc
  let c := endCompactCodeClosed C
  let f := endCompactRectangleRequest∘endCompactJoinInput c
  refine ⟨f,endCompact_rectangleRequest_continuous.comp (endCompact_join_continuous c),?_⟩
  ext x
  change x∈S↔endCompactResidual a L ell r (endCompactFullBank endCompactUniversalQ) (f x)=a
  have res := (endCompact_residual_full_iff hc le pos drop first L r hr wc _ (f x)).trans
    (not_congr (endCompact_bank_threshold endCompactUniversalQ_closed le pos r hr mono cof _))
  rw [res]
  have hcoded (y : EndCompactReal) :
      (fun k=>(endCompactJoinInput c x k,y k))∈EndCompactLiveBranches endCompactUniversalQ ↔ (x,y)∈B := by
    change (¬∃ z,((fun k=>(endCompactJoinInput c x k,y k)),z)∈endCompactUniversalQ)↔_
    have xe : (∃ z,((fun k=>(endCompactJoinInput c x k,y k)),z)∈endCompactUniversalQ) ↔ (x,y)∈Bᶜ := by
      rw [C0eq]
      constructor
      · rintro ⟨z,hz⟩
        have h := (endCompact_universal_restricts_any_closed_graph hC x y z).1 hz
        exact ⟨((x,y),z),h,rfl⟩
      · rintro ⟨⟨⟨x',y'⟩,z⟩,hz,eqxy⟩
        cases eqxy
        exact ⟨z,(endCompact_universal_restricts_any_closed_graph hC x y z).2 hz⟩
    exact (not_congr xe).trans (by simp)
  have transfer :
      (∃ p∈EndCompactLiveBranches endCompactUniversalQ,
        (endCompactReadBank (f x)∩endCompactBranchNodes p).Infinite) ↔ x∈Sᶜ := by
    rw [eq]
    constructor
    · rintro ⟨p,hp,hi⟩
      have firstCoord := (endCompact_request_inf_iff _ p).1 hi
      let y : EndCompactReal := fun k=>(p k).2
      have pe : p=(fun k=>(endCompactJoinInput c x k,y k)) := by
        funext k
        exact Prod.ext (congrFun firstCoord k) rfl
      exact ⟨(x,y),(hcoded y).1 (pe ▸ hp),rfl⟩
    · rintro ⟨⟨x',y⟩,hy,rfl⟩
      refine ⟨fun k=>(endCompactJoinInput c x' k,y k),(hcoded y).2 hy,?_⟩
      exact (endCompact_request_inf_iff _ _).2 rfl
  exact ((not_congr transfer).trans (by simp)).symm

theorem endCompact_hard_on_Baire_reals
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (le : ell≤a) (pos : 0<ell)
    (drop : tail a ell<a) (first : ∀ s<ell,tail a s=a)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n) :
    EndCompactRequestHard {U | endCompactResidual a L ell r (endCompactFullBank endCompactUniversalQ) U=a} := by
  intro S hS
  let P := (endCompactBaireToReal '' Sᶜ)ᶜ
  have hP : EndCompactPiTwo P := by
    have h := endCompact_sigmaTwo_image_input endCompactBaireToReal_continuous
      endCompactBaireToReal_injective endCompactBaireToReal_borelRange hS
    simpa only [EndCompactPiTwo,P,compl_compl] using h
  obtain ⟨f,hf,eq⟩ := endCompact_hard_on_binary_reals hc le pos drop first L r hr mono cof hP
  refine ⟨f∘endCompactBaireToReal,hf.comp endCompactBaireToReal_continuous,?_⟩
  change S=endCompactBaireToReal ⁻¹' (f ⁻¹' {U |
    endCompactResidual a L ell r (endCompactFullBank endCompactUniversalQ) U=a})
  rw [← eq]
  ext x
  change x∈S ↔ ¬endCompactBaireToReal x∈endCompactBaireToReal '' Sᶜ
  constructor
  · rintro h ⟨y,hy,e⟩
    exact hy ((endCompactBaireToReal_injective e).symm ▸ h)
  · intro h
    by_contra hx
    exact h ⟨x,hx,rfl⟩

#print axioms endCompact_hard_on_binary_reals
#print axioms endCompact_hard_on_Baire_reals
end
end InvariantsUniversality.Chapter18
