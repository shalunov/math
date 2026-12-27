import IU1077LocalBankReadback
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Each arc is indexed by its increasing pair of occurrences, with
the two colors kept separate even if the same pair occurs twice. -/
abbrev PageArc (c : Hue) := {ij : D.Occ × D.Occ // ij.1 < ij.2 ∧ D.Stroke c ij.1 ij.2}

abbrev PageVertex := D.Occ ⊕ D.SignedFace
abbrev PagePiece := D.PageArc .raw ⊕ D.PageArc .bank ⊕ D.Address

theorem page_finite : Finite D.PageVertex ∧ Finite D.PagePiece := by
  constructor <;> infer_instance

theorem raw_index (i j : D.Occ) :
    (∃! e : D.PageArc .raw, e.val = (i,j)) ↔ i < j ∧ D.port j = mate (D.port i) := by
  constructor
  · rintro ⟨⟨p,h⟩,e,_⟩
    change p = _ at e
    subst p
    exact h
  intro h
  exact ⟨⟨(i,j),h⟩,rfl,fun _ e => Subtype.ext e⟩

theorem bank_index (i j : D.Occ) :
    (∃! e : D.PageArc .bank, e.val = (i,j)) ↔ i < j ∧ D.bankMate i = some j := by
  rw [D.bank_some]
  constructor
  · rintro ⟨⟨p,h⟩,e,_⟩
    change p = _ at e
    subst p
    exact h
  intro h
  exact ⟨⟨(i,j),h⟩,rfl,fun _ e => Subtype.ext e⟩

theorem bank_index_stem (u : D.Face) (t : D.Along u) :
    ∃! e : D.PageArc .bank, e.val = (D.frontPos u t,D.rearPos u t) :=
  (D.bank_index _ _).mpr ⟨D.front_before_rear u t,(D.local_bank_ranks u t).2.2.1⟩

theorem bank_stem_index (e : D.PageArc .bank) :
    ∃ (u : D.Face) (t : D.Along u), e.val.1 = D.frontPos u t ∧ e.val.2 = D.rearPos u t :=
  BankStep.ordered e.property.2 e.property.1

theorem page_no_cross (c : Hue) (i j k l : D.Occ) (a : i < j) (b : j < k) (d : k < l) :
    ¬ (D.Stroke c i k ∧ D.Stroke c j l) := by
  cases c with
  | raw => exact D.raw_contour.1 i j k l a b d
  | bank => exact D.bank_noncrossing i j k l a b d

variable {D} {c : Hue}

theorem arc_order {e g : D.PageArc c} (h : e.val.1 < g.val.1) :
    e.val.2 < g.val.1 ∨ g.val.2 < e.val.2 := by
  rcases lt_trichotomy e.val.2 g.val.1 with lt|eq|gt
  · exact Or.inl lt
  · have a := e.property.2.symm
    rw [eq] at a
    have bad := a.unique g.property.2
    exact ((h.trans g.property.1).ne bad).elim
  right
  rcases lt_trichotomy g.val.2 e.val.2 with lt|eq|gt'
  · exact lt
  · have a := g.property.2.symm
    rw [eq] at a
    exact (h.ne (e.property.2.symm.unique a)).elim
  exact (D.page_no_cross c _ _ _ _ h gt gt' ⟨e.property.2,g.property.2⟩).elim

theorem arc_intervals (e g : D.PageArc c) (ne : e ≠ g) :
    e.val.2 < g.val.1 ∨ g.val.2 < e.val.1 ∨
    (e.val.1 < g.val.1 ∧ g.val.2 < e.val.2) ∨
    (g.val.1 < e.val.1 ∧ e.val.2 < g.val.2) := by
  rcases lt_trichotomy e.val.1 g.val.1 with h|h|h
  · rcases arc_order (e := e) (g := g) h with lt|lt
    · exact .inl lt
    exact .inr (.inr (.inl ⟨h,lt⟩))
  · have a := e.property.2
    rw [h] at a
    exact (ne (Subtype.ext (Prod.ext h (a.unique g.property.2)))).elim
  rcases arc_order (e := g) (g := e) h with lt|lt
  · exact .inr (.inl lt)
  exact .inr (.inr (.inr ⟨h,lt⟩))

theorem arc_endpoint_unique (e g : D.PageArc c) (i : D.Occ)
    (he : i = e.val.1 ∨ i = e.val.2) (hg : i = g.val.1 ∨ i = g.val.2) : e = g := by
  by_contra ne
  have ha := e.property.1
  have hb := g.property.1
  have bounds : e.val.1 ≤ i ∧ i ≤ e.val.2 := by
    rcases he with rfl|rfl
    · exact ⟨le_rfl,ha.le⟩
    exact ⟨ha.le,le_rfl⟩
  have other : g.val.1 ≤ i ∧ i ≤ g.val.2 := by
    rcases hg with rfl|rfl
    · exact ⟨le_rfl,hb.le⟩
    exact ⟨hb.le,le_rfl⟩
  rcases arc_intervals e g ne with h|h|⟨h,k⟩|⟨h,k⟩
  · exact (not_lt_of_ge (other.1.trans bounds.2)) h
  · exact (not_lt_of_ge (bounds.1.trans other.2)) h
  · exact he.elim (h.trans_le other.1).ne' (other.2.trans_lt k).ne
  exact hg.elim (h.trans_le bounds.1).ne' (bounds.2.trans_lt k).ne

variable (D)
theorem raw_incident (i : D.Occ) :
    ∃! e : D.PageArc .raw, i = e.val.1 ∨ i = e.val.2 := by
  obtain ⟨j,hj,_⟩ := Raw.opposite_exists D.sewn (D.occ_at i)
  let k := D.atOccurrence hj
  have hm : D.RawStep i k := D.read_occurrence hj
  rcases lt_or_gt_of_ne hm.ne with lt|lt
  · exact ⟨⟨(i,k),lt,hm⟩,.inl rfl,fun g hg => arc_endpoint_unique g _ i hg (.inl rfl)⟩
  exact ⟨⟨(k,i),lt,hm.symm⟩,.inr rfl,fun g hg => arc_endpoint_unique g _ i hg (.inr rfl)⟩

theorem bank_avoids_site (a : D.Address) (e : D.PageArc .bank) :
    D.site a ≠ e.val.1 ∧ D.site a ≠ e.val.2 := by
  constructor
  · intro he
    have h := e.property.2
    rw [← he] at h
    exact D.site_free a _ h
  intro he
  have h := e.property.2.symm
  rw [← he] at h
  exact D.site_free a _ h

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
