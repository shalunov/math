module
public import Read10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local
variable {α : Type} {U : Set (α → ℂ)} {t y d ε : α → ℝ} {f : ℝ → ℝ}

def RR (f : ℝ → ℝ) := Read (fun t => (f t : ℂ))
theorem RR.use (hf : RR f) (ht : Term U t) (P : α → ℝ → Prop)
    (h : Pred (extra U 1) (fun a => P a.1 (readV a.2 0))) :
    Pred U (fun a => P a (f (t a))) := by
  have h' := Read.use (f := fun t => (f t : ℂ)) hf ht (fun a z => P a z.re) h
  simpa using h'

theorem RR.less (hf : RR f) (ht : Term U t) (hy : Term U y) :
    Pred U (fun a => f (t a) < f (y a)) := by
  apply hf.use ht (fun a x => x < f (y a))
  apply hf.use (wc hy 1) (fun a z => readV a.2 0 < z)
  exact lt (wc (read_tuple U 1 0) 1) (read_tuple _ 1 0)

theorem RR.slope (hf : RR f) (ht : Term U t) (hy : Term U y)
    (hd : Term U d) (he : Term U ε) :
    Pred U (fun a => dist ((f (y a)-f (t a))/(y a-t a)) (d a) < ε a) := by
  apply hf.use ht (fun a x => dist ((f (y a)-x)/(y a-t a)) (d a) < ε a)
  apply hf.use (wc hy 1) (fun a z =>
    dist ((z-readV a.2 0)/(y a.1-t a.1)) (d a.1) < ε a.1)
  refine close ?_ (wc (wc hd 1) 1) (wc (wc he 1) 1)
  simp only [Term,Complex.ofReal_div]
  exact (sub (read_tuple (extra U 1) 1 0) (wc (read_tuple U 1 0) 1)).div
    (wc (wc (sub hy ht) 1) 1)

theorem RR.has (hf : RR f) (ht : Term U t) (hd : Term U d) :
    Pred U (fun a => HasDerivAt f (d a) (t a)) := by
  simp only [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhdsWithin_nhds,
    slope_def_field,mem_compl_iff,mem_singleton_iff]
  apply allR (fun a e => 0 < e → ∃ δ > (0:ℝ), ∀ y : ℝ, ¬y = t a →
    dist y (t a) < δ → dist ((f y - f (t a))/(y-t a)) (d a) < e)
  have e := read_tuple U 1 0
  refine impl (lt (lit 0) e) ?_
  apply exR (fun (a : α × Point 1) δ => 0 < δ ∧ ∀ y : ℝ, ¬y = t a.1 →
    dist y (t a.1) < δ → dist ((f y-f (t a.1))/(y-t a.1)) (d a.1) < readV a.2 0)
  have δ := read_tuple (extra U 1) 1 0
  refine (lt (lit 0) δ).conj ?_
  apply allR (fun (a : (α × Point 1) × Point 1) y => ¬y = t a.1.1 → dist y (t a.1.1) < readV a.2 0 →
    dist ((f y-f (t a.1.1))/(y-t a.1.1)) (d a.1.1) < readV a.1.2 0)
  have y := read_tuple (extra (extra U 1) 1) 1 0
  have s := wc (wc (wc ht 1) 1) 1
  exact impl (Local.eq y s).neg (impl (close y s (wc δ 1))
    (hf.slope s y (wc (wc (wc hd 1) 1) 1) (wc (wc e 1) 1)))

theorem RR.diff (hf : RR f) : Simple (fun t => DifferentiableAt ℝ f t) := by
  intro α U t ht
  apply (exR (fun a d => HasDerivAt f d (t a))
    (hf.has (wc ht 1) (read_tuple _ 1 0))).congr
  exact fun _ => ⟨fun ⟨_,h⟩ => h.differentiableAt,fun h => ⟨_,h.hasDerivAt⟩⟩

theorem RR.derivative (hf : RR f) : RR (deriv f) := by
  intro α U t z ht hz
  have ht' := hf.has ht hz.re
  have h := either (ht'.conj (Form.eq hz.re hz))
    ((hf.diff ht).neg.conj (Form.eq (.const 0) hz))
  apply h.congr
  intro a
  constructor
  · rintro (⟨h,e⟩|⟨h,e⟩)
    · change ((deriv f (t a) : ℝ) : ℂ) = z a; rw [h.deriv]; exact e
    change ((deriv f (t a) : ℝ) : ℂ) = z a
    rw [deriv_zero_of_not_differentiableAt h,Complex.ofReal_zero]; exact e
  intro he
  by_cases hd : DifferentiableAt ℝ f (t a)
  · left
    rw [← he,Complex.ofReal_re]
    exact ⟨hd.hasDerivAt,rfl⟩
  right
  exact ⟨hd,by simpa [deriv_zero_of_not_differentiableAt hd] using he⟩
end EAC.ResultI.Count.HP.Path
end
