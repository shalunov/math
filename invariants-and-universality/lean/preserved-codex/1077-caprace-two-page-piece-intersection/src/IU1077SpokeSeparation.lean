import IU1077ArcSeparation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem spoke_height {a : D.Address} {p : ℝ × ℝ} (h : D.OnSpoke a p) :
    -(1/2) ≤ p.2 ∧ p.2 ≤ 0 := by
  obtain ⟨t,h₀,h₁,rfl⟩ := h
  simp only [spokePoint]
  constructor <;> linarith

theorem spoke_slab {a : D.Address} {p : ℝ × ℝ} (h : D.OnSpoke a p) :
    D.InSlab (D.faceLabel a) p.1 := by
  obtain ⟨t,h₀,h₁,rfl⟩ := h
  obtain ⟨lo,hi⟩ := D.center_slab (D.faceLabel a)
  obtain ⟨l,r⟩ := D.site_slab a
  have s : 0 ≤ 1 - t := sub_nonneg.mpr h₁
  constructor
  · change _ ≤ (1-t) * D.centerX (D.faceLabel a) + t * D.posX (D.site a)
    linarith only [mul_le_mul_of_nonneg_left lo s,mul_le_mul_of_nonneg_left l h₀]
  change (1-t) * D.centerX (D.faceLabel a) + t * D.posX (D.site a) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hi s,mul_le_mul_of_nonneg_left r h₀]

theorem spoke_baseline {a : D.Address} {p : ℝ × ℝ} (h : D.OnSpoke a p) (hz : p.2 = 0) :
    p = D.pagePoint (.inl (D.site a)) := by
  obtain ⟨t,_,_,e⟩ := h
  rw [e] at hz ⊢
  change (t-1)/2 = 0 at hz
  rw [show t = 1 by linarith,(D.spoke_ends a).2]

theorem spoke_center {a : D.Address} {p : ℝ × ℝ} (h : D.OnSpoke a p)
    (hz : p.2 = -(1/2)) : p = D.pagePoint (.inr (D.faceLabel a)) := by
  obtain ⟨t,_,_,e⟩ := h
  rw [e] at hz ⊢
  change (t-1)/2 = -(1/2) at hz
  rw [show t = 0 by linarith,(D.spoke_ends a).1]

theorem spoke_intersection {a b : D.Address} (ne : a ≠ b) {p : ℝ × ℝ}
    (h : D.OnSpoke a p) (k : D.OnSpoke b p) :
    D.faceLabel a = D.faceLabel b ∧ p = D.pagePoint (.inr (D.faceLabel a)) := by
  have hs := D.slab_unique (D.spoke_slab h) (D.spoke_slab k)
  refine ⟨hs,?_⟩
  obtain ⟨t,_,_,ht⟩ := h
  obtain ⟨s,_,_,hs'⟩ := k
  have eq := ht.symm.trans hs'
  have y : (t-1)/2 = (s-1)/2 := congrArg Prod.snd eq
  have ts : s = t := by linarith
  subst s
  have xx := congrArg Prod.fst eq
  simp only [spokePoint,hs] at xx
  have tt : t = 0 := by
    by_contra ht'
    exact ne (D.site_injective (D.posX_injective (mul_left_cancel₀ ht' (add_left_cancel xx))))
  rw [ht,tt,(D.spoke_ends a).1]

theorem raw_spoke_intersection {e : D.PageArc .raw} {a : D.Address} {p : ℝ × ℝ}
    (h : D.OnArc e p) (k : D.OnSpoke a p) :
    p = D.pagePoint (.inl (D.site a)) ∧ (D.site a = e.val.1 ∨ D.site a = e.val.2) := by
  have eq := D.spoke_baseline k (le_antisymm (D.spoke_height k).2 (D.raw_above h))
  rw [eq] at h
  exact ⟨eq,(D.arc_baseline_iff e _).mp h⟩

theorem bank_spoke_disjoint {e : D.PageArc .bank} {a : D.Address} {p : ℝ × ℝ}
    (h : D.OnArc e p) (k : D.OnSpoke a p) : False := by
  have lo := D.bank_under_slab h (D.spoke_slab k)
  have hi := (D.spoke_height k).1
  linarith

theorem center_off_arc {c : Hue} (e : D.PageArc c) (s : D.SignedFace) :
    ¬ D.OnArc e (D.pagePoint (.inr s)) := by
  intro h
  cases c with
  | raw =>
    have bad : (0 : ℝ) ≤ -(1/2) := D.raw_above h
    linarith
  | bank =>
    have bad : -(1/2 : ℝ) ≤ -1 := D.bank_under_slab h (D.center_slab s)
    linarith

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
