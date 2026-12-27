import IU1077BankSlabs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

def pagePoint : D.PageVertex → ℝ × ℝ
  | .inl i => (D.posX i,0)
  | .inr s => (D.centerX s,-(1/2))

theorem pagePoint_injective : Function.Injective D.pagePoint := by
  intro v w he
  have h := congrArg Prod.fst he
  have k := congrArg Prod.snd he
  rcases v with i|s <;> rcases w with j|t
  · exact congrArg Sum.inl (D.posX_injective h)
  · change (0 : ℝ) = -(1/2) at k
    linarith
  · change -(1/2 : ℝ) = 0 at k
    linarith
  change D.centerX s = D.centerX t at h
  have ht := D.center_slab t
  rw [← h] at ht
  exact congrArg Sum.inr (D.slab_unique (D.center_slab s) ht)

/-- Endpoints of a named piece, using distinct tags for the two pages. -/
def pageEnds : D.PagePiece → D.PageVertex × D.PageVertex
  | .inl e => (.inl e.val.1,.inl e.val.2)
  | .inr (.inl e) => (.inl e.val.1,.inl e.val.2)
  | .inr (.inr a) => (.inr (D.faceLabel a),.inl (D.site a))

def pageIncident (e : D.PagePiece) (v : D.PageVertex) :=
  v = (D.pageEnds e).1 ∨ v = (D.pageEnds e).2

theorem pageEnds_ne (e : D.PagePiece) : (D.pageEnds e).1 ≠ (D.pageEnds e).2 := by
  rcases e with e|e|a
  · exact fun h => e.property.1.ne (Sum.inl.inj h)
  · exact fun h => e.property.1.ne (Sum.inl.inj h)
  simp only [pageEnds,ne_eq,reduceCtorEq,not_false_eq_true]

theorem page_has_incidence (v : D.PageVertex) : ∃ e, D.pageIncident e v := by
  rcases v with i|s
  · obtain ⟨e,h,_⟩ := D.raw_incident i
    exact ⟨.inl e,h.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
  exact ⟨.inr (.inr (D.anchor s)),.inl (congrArg Sum.inr (D.anchor_label s).symm)⟩

def pageSign : Hue → ℝ → ℝ
  | .raw => id
  | .bank => Neg.neg

def arcHeight {c : Hue} (e : D.PageArc c) (X : ℝ) :=
  (X - D.posX e.val.1) * (D.posX e.val.2 - X)

def OnArc {c : Hue} (e : D.PageArc c) (p : ℝ × ℝ) :=
  D.posX e.val.1 ≤ p.1 ∧ p.1 ≤ D.posX e.val.2 ∧ p.2 = pageSign c (D.arcHeight e p.1)

def spokePoint (a : D.Address) (t : ℝ) : ℝ × ℝ :=
  ((1-t) * D.centerX (D.faceLabel a) + t * D.posX (D.site a), (t-1)/2)

def OnSpoke (a : D.Address) (p : ℝ × ℝ) :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = D.spokePoint a t

def OnPiece : D.PagePiece → ℝ × ℝ → Prop
  | .inl e => D.OnArc e
  | .inr (.inl e) => D.OnArc e
  | .inr (.inr a) => D.OnSpoke a

theorem arc_ends {c : Hue} (e : D.PageArc c) :
    D.OnArc e (D.pagePoint (.inl e.val.1)) ∧ D.OnArc e (D.pagePoint (.inl e.val.2)) := by
  have h := (D.posX_lt e.property.1).le
  cases c <;> simp [OnArc,pagePoint,pageSign,arcHeight,h]

theorem spoke_ends (a : D.Address) :
    D.spokePoint a 0 = D.pagePoint (.inr (D.faceLabel a)) ∧
    D.spokePoint a 1 = D.pagePoint (.inl (D.site a)) := by
  simp [spokePoint,pagePoint,neg_div]

theorem spoke_injective (a : D.Address) : Function.Injective (D.spokePoint a) := by
  intro t s h
  have e : (t-1)/2 = (s-1)/2 := congrArg Prod.snd h
  linarith

theorem page_endpoints (e : D.PagePiece) :
    D.OnPiece e (D.pagePoint (D.pageEnds e).1) ∧ D.OnPiece e (D.pagePoint (D.pageEnds e).2) := by
  rcases e with e|e|a
  · exact D.arc_ends e
  · exact D.arc_ends e
  exact ⟨⟨0,le_rfl,zero_le_one,(D.spoke_ends a).1.symm⟩,
         ⟨1,zero_le_one,le_rfl,(D.spoke_ends a).2.symm⟩⟩

theorem incident_on_piece {e : D.PagePiece} {v : D.PageVertex} (h : D.pageIncident e v) :
    D.OnPiece e (D.pagePoint v) := by
  rcases h with rfl|rfl
  · exact (D.page_endpoints e).1
  exact (D.page_endpoints e).2

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
