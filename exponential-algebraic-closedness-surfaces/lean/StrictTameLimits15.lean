module
public import StrictPhysicalPath15
public import ReverseAtoms14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Uniform
variable {I J:Type} {n:ℕ}
abbrev unaryScalar (f:ℝ→ℝ):=MapR true (fun _:Fin 0→ℝ=>f)
abbrev unaryTest (P:ℝ→Prop):=Test true (fun _:Fin 0→ℝ=>P)
theorem tail_decision {P:ℝ→Prop} (h:unaryTest P): (∀ᶠ t in atTop,P t) ∨ (∀ᶠ t in atTop,¬P t):=by
  obtain ⟨a,yes|no⟩:=test_tail (P:=fun _:Fin 0→ℝ=>P) (of_unary Count.HP.Path.native_unary) h 0
  · exact .inl ((eventually_gt_atTop a).mono fun t ht=>yes t ht)
  · exact .inr ((eventually_gt_atTop a).mono fun t ht=>no t ht)
theorem tail_cut {f:ℝ→ℝ} (h:unaryScalar f) (q:ℝ):unaryTest (fun t=>q<f t):=by
  intro α U x t hx ht
  exact plug (F:=fun _:Fin 0→ℝ=>f) h hx ht (fun _ y=>q<y) (Uniform.lt (c _) (fresh true _))
theorem bounded_limit {f:ℝ→ℝ} (h:unaryScalar f) (lo hi:ℝ) (bounds:∀ᶠ t in atTop,lo≤f t ∧f t≤hi):
    ∃s:ℝ,Tendsto f atTop (𝓝 s):=by
  let S:Set ℝ:={q|∀ᶠ t in atTop,q<f t}
  have ne:S.Nonempty:=⟨lo-1,bounds.mono fun _ e=>by linarith [e.1]⟩
  have ub:BddAbove S:=⟨hi,fun q hq=>by obtain ⟨t,le,lt⟩:=(bounds.and (show ∀ᶠ t in atTop,q<f t from hq)).exists;linarith [le.2]⟩
  refine ⟨sSup S,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro c hc
    obtain ⟨b,bs,cb⟩:=(lt_csSup_iff ub ne).1 hc
    exact (show ∀ᶠ t in atTop,b<f t from bs).mono fun t h=>cb.trans h
  · intro c hc
    obtain ⟨v,hi,lo⟩:=exists_between hc
    rcases tail_decision (P:=fun t=>v<f t) (tail_cut h v) with pos|neg
    · exact False.elim (hi.not_ge (le_csSup ub (show v∈S from pos)))
    · exact neg.mono fun t test=>(le_of_not_gt test).trans_lt lo

theorem scalar_lt {f g:ℝ→ℝ} (hf:unaryScalar f) (hg:unaryScalar g):unaryTest (fun t=>f t<g t):=by
  intro α U x t hx ht
  apply plug (F:=fun _:Fin 0→ℝ=>f) hf hx ht (fun a y=>y<g (t a))
  exact plug (F:=fun _:Fin 0→ℝ=>g) hg (wv hx) (w ht) (fun a y=>Local.readV a.2 0<y) (Uniform.lt (w (fresh true U)) (fresh true _))
theorem stable_pivot [Fintype J] [Nonempty J] (f:J→ℝ→ℝ) (hf:∀j,unaryScalar (f j)):
    ∃j:J,∀ᶠ t in atTop,∀i,f i t≤f j t:=by
  classical
  have dec (j:J): (∀ᶠ t in atTop,∀i,f i t≤f j t) ∨ (∀ᶠ t in atTop,¬∀i,f i t≤f j t):=by
    apply tail_decision;intro α U x t hx ht
    exact Form.all _ (fun i=>((scalar_lt (hf j) (hf i) hx ht).neg).congr fun _=>not_lt)
  by_contra hbad
  have bad (i:J):¬∀ᶠ t in atTop,∀j,f j t≤f i t:=fun e=>hbad ⟨i,e⟩
  have none:∀ᶠ t:ℝ in atTop,∀i,¬∀j,f j t≤f i t:=eventually_all.mpr fun i=>(dec i).resolve_left (bad i)
  obtain ⟨t,now⟩:=none.exists
  obtain ⟨j,_,max⟩:=Finset.exists_max_image Finset.univ (fun i=>f i t) Finset.univ_nonempty
  exact now j (fun i=>max i (Finset.mem_univ i))
end EAC.ResultI.Phase15
end
