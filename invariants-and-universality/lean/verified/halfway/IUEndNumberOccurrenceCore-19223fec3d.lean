import IUEndNumberBranchSystem
import IUEndNumberCardinalCore

open Set Function Ordinal Order MeasureTheory Topology Cardinal
open scoped Classical Topology ENNReal Cardinal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u

theorem endNumber_branchSystem_cover_lower
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (hEll : ell≤a) (pEll : 0<ell)
    (drop : Chapter1.tail a ell<a) (first : ∀ s<ell,Chapter1.tail a s=a)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    (Γ : Set EndNumberBranches) (inf : Γ.Infinite) (V : Set (Set EndNumberTree))
    (isSmall : ∀ U∈V,∀ x∈Γ,(U∩endNumberBranch x).Finite)
    (ant : ∀ A,EndNumberAntichain A→A∈V)
    {W : Type (u+1)} (j : W→EndNumberTree→Ordinal.{u})
    (cover : EndNumberCover (a:=a) L (endNumberBoundS (V:=V)) endNumberBoundT (endNumberBoundQ L ell r) j) :
    Cardinal.lift.{u+1} (Cardinal.mk ↑Γ)≤Cardinal.mk W := by
  let S := endNumberBoundS (V:=V)
  let T := endNumberBoundT (V:=V)
  let Q := endNumberBoundQ L ell r (V:=V)
  have admiss (v : EndNumberTree→Ordinal.{u}) :=
    endNumber_boundSystem_admissible hc hEll pEll L r hr (fun b hb=>let ⟨n,h⟩ := cof b hb; ⟨n,h.le⟩) V v
  have forms (k : W) := (admiss (j k)).1 (cover.1 k)
  have lt (k : W) (t : EndNumberTree) : j k t<ell := by
    have sing : EndNumberAntichain {t} := by
      intro u w hu hw _
      exact (mem_singleton_iff.1 hu).trans (mem_singleton_iff.1 hw).symm
    exact (Chapter1.le_cut (forms k).1 (mem_singleton t)).trans_lt ((forms k).2.2 {t} (ant {t} sing))
  let G (k : W) := {x : EndNumberBranches | Chapter1.cut (j k) (endNumberBranch x)=ell}
  have gf (k : W) : (G k).Finite := endNumber_finitely_many_reached_branches r hr cof (j k) (lt k)
    (fun A hA=>(forms k).2.2 A (ant A hA))
  have each (x : Γ) : ∃ k,x.val∈G k := by
    let v := endNumberBranchVector r x.val
    have vlt := endNumberBranchVector_lt pEll r hr x.val
    have ok : CutAdmissible (a:=a) L S T Q v := (admiss v).2
      ⟨fun t=>(vlt t).le.trans hEll,Chapter1.cut_le_height (fun t=>(vlt t).le) Set.univ,
        fun U hU=>endNumberBranchVector_cut_of_finite pEll r hr x.val U (isSmall U hU x.val x.property)⟩
    have i : (endNumberBranch x.val).Infinite := Set.infinite_range_of_injective (fun m n e=>by
      have he := congrArg List.length e
      simpa only [endNumberWord_length] using he)
    have hit : Chapter1.cut v (endNumberBranch x.val)=ell :=
      endNumberBranchVector_cut_of_infinite pEll r hr mono cof x.val _ (inter_self _ ▸ i)
    obtain ⟨k,hk⟩ := cover.2 (endNumberBranch x.val)
    refine ⟨k,?_⟩
    have cap (t : EndNumberTree) : j k t≤ell := (lt k t).le
    have le := Chapter1.cut_le_height cap (endNumberBranch x.val)
    refine le.antisymm (le_of_not_gt fun h=>?_ )
    have bound : ResidualCut a L S T Q (endNumberBranch x.val)≤Chapter1.tail a ell := by
      have lo : ResidualCut a L S T Q (endNumberBranch x.val)≤
          Chapter1.tail a (Chapter1.cut v (endNumberBranch x.val)) := Chapter1.minResidual_le ok a _
      rwa [hit] at lo
    have eq := first _ h
    rw [eq] at hk
    rw [← hk] at bound
    exact drop.not_ge bound
  choose pick hPick using each
  let through (x : ↑Γ) : Σ k : W,↑(G k) := ⟨pick x,⟨x.val,hPick x⟩⟩
  have through_inj : Injective through := fun _ _ e=>Subtype.ext
    (congrArg (fun p : Σ k : W,↑(G k)=>p.2.val) e)
  let _ : ∀ k,Finite ↑(G k) := fun k=>(gf k).to_subtype
  have winf : Infinite W := by
    apply not_finite_iff_infinite.1
    intro h
    let _ : Finite W := h
    let _ : Infinite ↑Γ := inf.to_subtype
    exact Finite.false (Finite.of_injective through through_inj)
  have encE (k : W) := Countable.exists_injective_nat ↑(G k)
  choose enc einj using encE
  let read (x : Σ k : W,↑(G k)) : W×ℕ := ⟨x.1,enc x.1 x.2⟩
  have read_inj : Injective read := by
    rintro ⟨k,x⟩ ⟨l,y⟩ e
    have kl : k=l := congrArg Prod.fst e
    subst l
    exact congrArg (Sigma.mk k) (einj k (congrArg Prod.snd e))
  let f : ULift.{u+1} ↑Γ→W×ℕ := read∘through∘ULift.down
  have inj : Injective f := read_inj.comp (through_inj.comp ULift.down_injective)
  have le := Cardinal.mk_le_of_injective inj
  have wle : ℵ₀≤Cardinal.mk W := le_of_not_gt fun h=>Finite.not_infinite (Cardinal.mk_lt_aleph0_iff.1 h) winf
  rw [Cardinal.mk_uLift,Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0,
    Cardinal.mul_eq_left wle wle Cardinal.aleph0_ne_zero] at le
  exact le

theorem endNumber_branchSystem_cover_upper
    {a ell : Ordinal.{u}} (hc : Countable (Iio a)) (hEll : ell≤a) (pEll : 0<ell)
    (first : ∀ s<ell,Chapter1.tail a s=a)
    (L : LadderSystem.{u}) (r : ℕ→Ordinal.{u}) (hr : ∀ n,r n<ell)
    (mono : Monotone r) (cof : ∀ b<ell,∃ n,b<r n)
    (Γ : Set EndNumberBranches) (hn : Γ.Nonempty) :
    EndNumberCover (a:=a) L (endNumberBoundS (V:=EndNumberBranchFiniteBank Γ)) endNumberBoundT
      (endNumberBoundQ L ell r) (fun x : ↑Γ=>endNumberBranchVector r x.val) := by
  let V := EndNumberBranchFiniteBank Γ
  let S := endNumberBoundS (V:=V)
  let T := endNumberBoundT (V:=V)
  let Q := endNumberBoundQ L ell r (V:=V)
  let v (x : ↑Γ) := endNumberBranchVector r x.val
  have admiss (q : EndNumberTree→Ordinal.{u}) :=
    endNumber_boundSystem_admissible hc hEll pEll L r hr (fun b hb=>let ⟨n,h⟩ := cof b hb; ⟨n,h.le⟩) V q
  have ok (x : Γ) : CutAdmissible (a:=a) L S T Q (v x) := by
    have vl := endNumberBranchVector_lt pEll r hr x.val
    exact (admiss (v x)).2 ⟨fun t=>(vl t).le.trans hEll,
      Chapter1.cut_le_height (fun t=>(vl t).le) Set.univ,fun U hU=>
        endNumberBranchVector_cut_of_finite pEll r hr x.val U (hU x.val x.property)⟩
  refine ⟨ok,?_⟩
  intro U
  let x₀ : Γ := ⟨hn.choose,hn.choose_spec⟩
  obtain ⟨q,hq,hit⟩ := Chapter1.minResidual_attained ⟨v x₀,ok x₀⟩ a U
  by_cases hU : U∈V
  · have qTail := first _ (((admiss q).1 hq).2.2 U hU)
    exact ⟨x₀,(first _ (((admiss (v x₀)).1 (ok x₀)).2.2 U hU)).trans (qTail.symm.trans hit)⟩
  · have inf : ∃ x∈Γ,(U∩endNumberBranch x).Infinite := by
      by_contra! n
      exact hU n
    obtain ⟨x,hx,hi⟩ := inf
    let x₁ : Γ := ⟨x,hx⟩
    have eq := endNumberBranchVector_cut_of_infinite pEll r hr mono cof x U hi
    have qsmall (t : EndNumberTree) : q t≤ell :=
      (Chapter1.le_cut hq.1 (mem_univ t)).trans ((admiss q).1 hq).2.1
    have le : Chapter1.tail a ell≤ResidualCut a L S T Q U :=
      (Chapter1.tail_antitone a (Chapter1.cut_le_height qsmall U)).trans_eq hit
    have rev : ResidualCut a L S T Q U≤Chapter1.tail a (Chapter1.cut (endNumberBranchVector r x) U) :=
      Chapter1.minResidual_le (ok x₁) a U
    refine ⟨x₁,?_⟩
    change Chapter1.tail a (Chapter1.cut (endNumberBranchVector r x) U)=ResidualCut a L S T Q U
    rw [eq] at rev ⊢
    exact le.antisymm rev

#print axioms endNumber_branchSystem_cover_lower
#print axioms endNumber_branchSystem_cover_upper
end
end InvariantsUniversality.Chapter18
