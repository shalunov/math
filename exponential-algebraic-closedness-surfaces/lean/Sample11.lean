module
public import Horner11
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path.RealSigns
variable {α : Type} {A : Params α} {p : α × ℝ → ℝ} {P : α × ℝ → Prop}

theorem fiber (hp : Poly A p) (x : α) : ∃ q : Polynomial ℝ, ∀ t, p (x,t) = q.eval t := by
  induction hp with
  | @coeff c h => exact ⟨Polynomial.C (c x),fun _ => (Polynomial.eval_C).symm⟩
  | var => exact ⟨Polynomial.X,fun _ => (Polynomial.eval_X).symm⟩
  | add _ _ i j =>
    obtain ⟨u,hu⟩ := i
    obtain ⟨v,hv⟩ := j
    exact ⟨u+v,fun t => by simp [hu,hv]⟩
  | mul _ _ i j =>
    obtain ⟨u,hu⟩ := i
    obtain ⟨v,hv⟩ := j
    exact ⟨u*v,fun t => by simp [hu,hv]⟩

theorem away (hp : Poly A p) (x : α) (y : ℝ) (hy : y ∉ roots p x) :
    ∀ᶠ u in 𝓝 y, 0 < p (x,u) ↔ 0 < p (x,y) := by
  obtain ⟨q,hq⟩ := fiber hp x
  by_cases hz : q = 0
  · simp [hq,hz]
  have hf : {t | p (x,t) = 0}.Finite := by
    simpa only [hq,Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hz
  rw [roots,dite_eq_left hf] at hy
  have hn : q.eval y ≠ 0 := by simpa [hq] using hy
  have hc := q.continuous.continuousAt (x := y) |>.tendsto
  simp only [hq]
  rcases hn.lt_or_gt with h|h
  · filter_upwards [hc.eventually_lt_const h] with u hu
    exact iff_of_false hu.not_gt h.not_gt
  filter_upwards [hc.eventually_const_lt h] with u hu
  exact iff_of_true hu h

/-- Look for a successful sample on the distinct real roots of any atom.
    If there is none, truth is locally constant at every successful sample. -/
theorem samples (tq : TarskiQuery) (h : Semi (up A) P) {B : α × ℝ → Prop}
    (hb : Semi (up A) B) :
    ∃ H : α → Prop, Semi A H ∧ (∀ x, H x → ∃ y, B (x,y)) ∧
      ∀ x, ¬H x → ∀ y, B (x,y) → ∀ᶠ u in 𝓝 y, P (x,u) ↔ P (x,y) := by
  induction h with
  | pos hp =>
    refine ⟨_,root_test tq hp hb,?_,?_⟩
    · rintro x ⟨y,_,hy⟩
      exact ⟨y,hy⟩
    exact fun x hx y hy => away hp x y (fun he => hx ⟨y,he,hy⟩)
  | neg _ ih =>
    obtain ⟨H,a,b,c⟩ := ih
    exact ⟨H,a,b,fun x hx y hy => (c x hx y hy).mono fun _ e => not_congr e⟩
  | conj _ _ i j =>
    obtain ⟨H,a,b,c⟩ := i
    obtain ⟨K,d,e,f⟩ := j
    refine ⟨_,a.disj d,fun x h => h.elim (b x) (e x),?_⟩
    intro x hx y hy
    exact ((c x (not_or.mp hx).1 y hy).and (f x (not_or.mp hx).2 y hy)).mono
      fun _ t => and_congr t.1 t.2

theorem at_zero (h : Semi (up A) P) : Semi A (fun x => P (x,0)) := by
  induction h with
  | @pos p hp =>
    change Poly A p at hp
    apply Semi.pos (f := fun x => p (x,0))
    induction hp with
    | coeff h => exact h
    | var => exact A.const 0
    | add _ _ i j => exact A.add i j
    | mul _ _ i j => exact A.mul i j
  | neg _ ih => exact ih.neg
  | conj _ _ i j => exact i.conj j

theorem outside {Q : ℝ → Prop} {y : ℝ} (hy : ¬Q y)
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), ¬Q (y + t*1))
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), ¬Q (y + t*(-1))) :
    ∀ᶠ u in 𝓝 y, ¬Q u := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  obtain ⟨b,hb,j⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  change (0:ℝ) < a at ha
  change (0:ℝ) < b at hb
  filter_upwards [Ioo_mem_nhds (show y-b < y by linarith) (show y < y+a by linarith)]
    with u hu
  rcases lt_trichotomy u y with l|rfl|r
  · have e : ¬Q (y + (y-u)*(-1)) := j (show y-u ∈ Ioo (0:ℝ) b from
      ⟨by linarith,by linarith [hu.1]⟩)
    rwa [show y + (y-u)*(-1) = u by ring] at e
  · exact hy
  have e : ¬Q (y + (u-y)*1) := h (show u-y ∈ Ioo (0:ℝ) a from
    ⟨by linarith,by linarith [hu.2]⟩)
  rwa [show y + (u-y)*1 = u by ring] at e

theorem projection (tq : TarskiQuery) : ScalarProjection := by
  intro α A P h
  obtain ⟨R,hR,hr⟩ := side h 1
  obtain ⟨L,hL,hl⟩ := side h (-1)
  obtain ⟨H,hH,w,localize⟩ := samples tq h (h.disj (hR.disj hL))
  apply ((at_zero h).disj hH).congr
  intro x
  constructor
  · rintro (h0|hw)
    · exact ⟨0,h0⟩
    obtain ⟨y,hy|hy|hy⟩ := w x hw
    · exact ⟨y,hy⟩
    · obtain ⟨t,ht⟩ := (hr x y).exists
      exact ⟨_,ht.mpr hy⟩
    obtain ⟨t,ht⟩ := (hl x y).exists
    exact ⟨_,ht.mpr hy⟩
  rintro ⟨u,hu⟩
  by_cases hw : H x
  · exact .inr hw
  left
  have hc : ∀ y, ∀ᶠ v in 𝓝 y, P (x,v) ↔ P (x,y) := by
    intro y
    by_cases hy : P (x,y) ∨ R (x,y) ∨ L (x,y)
    · exact localize x hw y hy
    have hn := not_or.mp hy
    have he := outside (Q := fun v => P (x,v)) hn.1
      ((hr x y).mono fun _ e z => hn.2 (.inl (e.mp z)))
      ((hl x y).mono fun _ e z => hn.2 (.inr (e.mp z)))
    exact he.mono fun _ e => iff_of_false e hn.1
  have cl : IsClopen {y : ℝ | P (x,y)} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun y hy => (hc y).mono fun _ e z => hy (e.mp z)
    exact isOpen_iff_mem_nhds.mpr fun y hy => (hc y).mono fun _ e => e.mpr hy
  exact show (0:ℝ) ∈ {y : ℝ | P (x,y)} from (cl.eq_univ ⟨u,hu⟩).symm ▸ mem_univ _
end EAC.ResultI.Count.HP.Path.RealSigns
end
