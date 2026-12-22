module
public import PfaffSeedCharts14
public import CharbonnelGrammar14
public import CharbonnelLimitThin14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.Generic14
open Many14 Charbonnel
variable {I J:Type} {d m n:ℕ}
variable (e:Fin m→Bool) (j:Fin m→Fin d) (o:Fin n→Fin d)

theorem raw_union (D:J→(I→ℝ)→Set (Space (d+m))) (q:I→ℝ):
    rawSet e j o (fun r=>⋃i,D i r) q=⋃i,rawSet e j o (D i) q := by
  ext z;constructor
  · rintro ⟨w,h,rfl⟩;obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,w,hi,rfl⟩
  intro h;obtain ⟨i,w,hi,rfl⟩:=mem_iUnion.mp h
  exact ⟨w,mem_iUnion.mpr ⟨i,hi⟩,rfl⟩

/-- One fixed semialgebraic guard on the very same exp/atan bank captures
the boundary of every closed projection. No new nonlinear witnesses or
parameters, and the entire guard image is meagre (not merely non-open). -/
theorem frontier_bank [Fintype I] {F:(I→ℝ)→Set (Space (d+m))} (hF:Format false F):
    ∃D:(I→ℝ)→Set (Space (d+m)),Format false D ∧ ∀q,
      rawSet e j o D q ⊆ rawSet e j o F q ∧ IsMeagre (rawSet e j o D q) ∧
      (IsClosed (rawSet e j o F q)→frontier (rawSet e j o F q)⊆rawSet e j o D q) := by
  classical
  let Q:=modelRows I e j o
  obtain ⟨k,a,cover⟩:=unbounded_charts Q 1 (by decide) hF
  let A (i:Fin k) (q:I→ℝ):=(a i).map q '' (a i).dom q
  have totals (q):rawSet e j o F q=⋃i,(a i).output q := by
    calc
      _=rawSet e j o (fun r=>⋃i,A i r) q := by rw [show F=(fun r=>⋃i,A i r) from funext cover]
      _=⋃i,rawSet e j o (A i) q:=raw_union .. 
      _=_:=by apply iUnion_congr;intro i;apply raw_patch 
  let B (ij:Fin k×Fin n) (q:I→ℝ) := (a ij.1).map q '' {x∈(a ij.1).dom q|(a ij.1).R q ij.2 x}
  let D (q:I→ℝ):=⋃ij,B ij q
  have each (ij):Format false (B ij):=image_format (a ij.1).defMap ((a ij.1).critical_format (by decide) ij.2)
  have defD:Format false D:=by
    apply format_of;intro α U q x hq hx
    exact (Form.all (fun v (ij:Fin k×Fin n)=>x v∉B ij (q v)) (fun ij=>(evalFormat (each ij) hq hx).neg)).neg.congr
      (fun v=>by simp [D])
  have equiv (ij:Fin k×Fin n) (q):rawSet e j o (B ij) q=(a ij.1).critical q ij.2 := by
    rw [show rawSet e j o (B ij) q=_ from raw_patch e j o (a ij.1) q {x∈(a ij.1).dom q|(a ij.1).R q ij.2 x}]
    apply congrArg (fun S=>(a ij.1).fn q Sum.inr '' S)
    ext;simp only [Patch.section,mem_ofPred_eq];tauto
  have dEq (q):rawSet e j o D q=⋃i,⋃l,(a i).critical q l := by
    rw [show rawSet e j o D q=⋃ij,rawSet e j o (B ij) q from raw_union ..]
    simp only [equiv]
    ext z;constructor
    · intro hz;obtain ⟨⟨i,l⟩,hl⟩:=mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨l,hl⟩⟩
    intro hz;obtain ⟨i,hl⟩:=mem_iUnion.mp hz;obtain ⟨l,h⟩:=mem_iUnion.mp hl
    exact mem_iUnion.mpr ⟨(i,l),h⟩
  refine ⟨D,defD,fun q=>⟨?_,?_,?_⟩⟩
  · rw [dEq,totals];apply iUnion_mono;intro i;apply iUnion_subset
    intro l _;rintro ⟨x,hx,rfl⟩;exact ⟨x,hx.1,rfl⟩
  · rw [dEq];exact isMeagre_iUnion fun i=>isMeagre_iUnion fun l=>(a i).meagre (by decide) q l
  intro cl;rw [dEq];exact covered_frontier a (by decide) q cl (totals q)

theorem capsule_description [Fintype I] (C:Capsule I n):
    Description (Option I→ℝ) C.set := by
  let R:=fun (_:Fin 0→ℝ) (x:Space C.width) (y:Space n)=>x∘C.out=y
  have h:Semirel R:=by
    intro α U q x y hq hx hy
    exact (Form.all _ (fun i=>Uniform.eq (hx (C.out i)) (hy i))).congr (fun _=>funext_iff.symm)
  have bank:=Description.bank C.format C.tags C.axis id
  exact Description.rel h bank (fun _=>0)

/-- Increasing compact subsets of a uniformly cut-bounded bank with thin
members cannot exhaust a dense proper trace. -/
theorem exhausted_nowhere [Fintype I] {E:(I→ℝ)→Set (Space n)} {C:Capsule I n}
    (ex:Exhausts C E) (q:I→ℝ) (thin:IsMeagre (E q)) : IsNowhereDense (E q) := by
  have em:interior (E q)=∅:=by
    by_contra! H;exact not_isMeagre_of_isOpen isOpen_interior H (thin.mono interior_subset)
  apply thin_lower_limit (capsule_description C).cuts (p:=fun k:ℕ=>Lift14.time q k) (f:=atTop)
  · rintro U op ⟨z,hc,hU⟩
    obtain ⟨w,hw,hEU⟩:=mem_closure_iff.mp hc U op hU
    obtain ⟨k,hk⟩:=mem_iUnion.mp ((ex q).2 ▸ hEU)
    filter_upwards [eventually_ge_atTop k] with t ht
    exact ⟨w,(ex q).1 ht hk,hw⟩
  exact Filter.Eventually.of_forall fun k => (C.cp _).isClosed.isNowhereDense_iff.mpr
    (subset_empty_iff.mp (em ▸ interior_mono ((ex q).2.symm ▸ subset_iUnion (fun k:ℕ=>C.set (Lift14.time q k)) k)))

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
