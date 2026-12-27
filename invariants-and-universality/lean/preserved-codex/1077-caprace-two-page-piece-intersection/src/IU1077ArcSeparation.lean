import IU1077PagePieces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

variable {c : Hue}

theorem arc_nonneg {e : D.PageArc c} {p : ℝ × ℝ} (h : D.OnArc e p) :
    0 ≤ D.arcHeight e p.1 :=
  mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.1)

theorem raw_above {e : D.PageArc .raw} {p : ℝ × ℝ} (h : D.OnArc e p) : 0 ≤ p.2 :=
  (D.arc_nonneg h).trans h.2.2.ge

theorem bank_below {e : D.PageArc .bank} {p : ℝ × ℝ} (h : D.OnArc e p) : p.2 ≤ 0 :=
  h.2.2.le.trans (neg_nonpos.mpr (D.arc_nonneg h))

theorem arc_baseline {e : D.PageArc c} {p : ℝ × ℝ} (h : D.OnArc e p) (hz : p.2 = 0) :
    (p = D.pagePoint (.inl e.val.1) ∨ p = D.pagePoint (.inl e.val.2)) := by
  have zero : D.arcHeight e p.1 = 0 := by
    have k := h.2.2.symm.trans hz
    cases c with
    | raw => exact k
    | bank => exact neg_eq_zero.mp k
  rcases mul_eq_zero.mp zero with hl|hr
  · exact .inl (Prod.ext (sub_eq_zero.mp hl) hz)
  exact .inr (Prod.ext (sub_eq_zero.mp hr).symm hz)

theorem arc_baseline_iff (e : D.PageArc c) (i : D.Occ) :
    D.OnArc e (D.pagePoint (.inl i)) ↔ i = e.val.1 ∨ i = e.val.2 := by
  constructor
  · intro h
    exact (D.arc_baseline h rfl).imp
      (fun h' => Sum.inl.inj (D.pagePoint_injective h'))
      (fun h' => Sum.inl.inj (D.pagePoint_injective h'))
  rintro (rfl|rfl)
  · exact (D.arc_ends e).1
  exact (D.arc_ends e).2

/-- Strict vertical separation even at the two endpoints of the inner arc. -/
theorem nested_height {e g : D.PageArc c} (left : e.val.1 < g.val.1)
    (right : g.val.2 < e.val.2) {X : ℝ} (hl : D.posX g.val.1 ≤ X) (hr : X ≤ D.posX g.val.2) :
    D.arcHeight g X < D.arcHeight e X := by
  have lt := D.posX_lt left
  have gt := D.posX_lt right
  have a : (X - D.posX g.val.1) * (D.posX g.val.2 - X) ≤
      (X - D.posX e.val.1) * (D.posX g.val.2 - X) :=
    mul_le_mul_of_nonneg_right (by linarith only [lt]) (sub_nonneg.mpr hr)
  exact a.trans_lt (mul_lt_mul_of_pos_left (by linarith only [gt])
    (sub_pos.mpr (lt.trans_le hl)))

theorem same_page_disjoint {e g : D.PageArc c} (ne : e ≠ g)
    {p : ℝ × ℝ} (h : D.OnArc e p) (k : D.OnArc g p) : False := by
  have eq : D.arcHeight e p.1 = D.arcHeight g p.1 := by
    have t := h.2.2.symm.trans k.2.2
    cases c with
    | raw => exact t
    | bank => exact neg_inj.mp t
  rcases arc_intervals e g ne with a|a|⟨a,b⟩|⟨a,b⟩
  · exact (D.posX_lt a).not_ge (k.1.trans h.2.1)
  · exact (D.posX_lt a).not_ge (h.1.trans k.2.1)
  · exact (D.nested_height (e := e) (g := g) a b k.1 k.2.1).ne eq.symm
  exact (D.nested_height (e := g) (g := e) a b h.1 h.2.1).ne eq

theorem bank_under_slab {e : D.PageArc .bank} {p : ℝ × ℝ} {s : D.SignedFace}
    (h : D.OnArc e p) (hs : D.InSlab s p.1) : p.2 ≤ -1 := by
  obtain ⟨l,r⟩ := D.bank_slab_gap e hs h.1 h.2.1
  have h₁ : 1 ≤ D.arcHeight e p.1 :=
    one_le_mul_of_one_le_of_one_le l r
  exact h.2.2.le.trans (neg_le_neg h₁)

theorem opposite_baseline {e : D.PageArc .raw} {g : D.PageArc .bank} {p : ℝ × ℝ}
    (h : D.OnArc e p) (k : D.OnArc g p) : p.2 = 0 :=
  le_antisymm (D.bank_below k) (D.raw_above h)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
