import IUGregoryActualPosetROCore

namespace EastonGround
open Set Function
open scoped Classical
universe p b

variable {P : Type p} [Preorder P] {B : Type b} [CompleteBooleanAlgebra B]

/-- The exact interface for a forcing presentation of a Boolean
completion. The dense image is nonzero and reflects the order;
the preorder itself need not be antisymmetric. -/
structure DenseROImage (P : Type p) (B : Type b) [Preorder P] [CompleteBooleanAlgebra B] where
  image : P → B
  le_iff : ∀ {s t}, image s ≤ image t ↔ s ≤ t
  nonzero : ∀ s, image s ≠ ⊥
  dense : ∀ {v}, v ≠ ⊥ → ∃ s, image s ≤ v

namespace DenseROImage

variable (D : DenseROImage P B)

private theorem meet_compl_ne_bot {x y : B} (h : ¬x ≤ y) : x ⊓ yᶜ ≠ ⊥ := by
  intro eq
  apply h
  simpa only [compl_compl] using
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr eq) : x ≤ (yᶜ)ᶜ)

private theorem le_of_meet_compl_eq_bot {x y : B} (h : x ⊓ yᶜ = ⊥) : x ≤ y := by
  simpa only [compl_compl] using
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h) : x ≤ (yᶜ)ᶜ)

def fromValue (x : B) : PosetRO P :=
  regularOpenOfLower {q | D.image q ≤ x}
    (fun _ _ hq ht => (D.le_iff.mpr hq).trans ht)

theorem mem_fromValue (x : B) (q : P) :
    q ∈ roSet (D.fromValue x) ↔ D.image q ≤ x := by
  change q ∈ roSet (regularOpenOfLower {s | D.image s ≤ x} _) ↔ _
  erw [mem_regularOpenOfLower]
  constructor
  · intro h
    by_contra no
    obtain ⟨t, ht⟩ := D.dense (meet_compl_ne_bot no)
    obtain ⟨s, hst, hs⟩ := h t (D.le_iff.mp (ht.trans inf_le_left))
    have bad : D.image s ≤ x ⊓ xᶜ :=
      le_inf hs (((D.le_iff.mpr hst).trans ht).trans inf_le_right)
    exact D.nonzero s (bot_unique (by rw [inf_compl_eq_bot] at bad; exact bad))
  · intro h t ht
    exact ⟨t, le_rfl, (D.le_iff.mpr ht).trans h⟩

noncomputable def toValue (U : PosetRO P) : B :=
  ⨆ q : {q : P // q ∈ roSet U}, D.image q.val

theorem image_le_toValue {U : PosetRO P} {q : P} (h : q ∈ roSet U) :
    D.image q ≤ D.toValue U :=
  le_iSup (fun t : {t : P // t ∈ roSet U} => D.image t.val) ⟨q,h⟩

theorem toValue_fromValue (x : B) : D.toValue (D.fromValue x) = x := by
  apply le_antisymm
  · exact iSup_le fun q => (D.mem_fromValue x q.val).mp q.property
  · apply le_of_meet_compl_eq_bot
    by_contra no
    obtain ⟨q,hq⟩ := D.dense no
    have mem : q ∈ roSet (D.fromValue x) := (D.mem_fromValue x q).mpr (hq.trans inf_le_left)
    have bad : D.image q ≤ D.toValue (D.fromValue x) ⊓ (D.toValue (D.fromValue x))ᶜ :=
      le_inf (D.image_le_toValue mem) (hq.trans inf_le_right)
    exact D.nonzero q (bot_unique (by rw [inf_compl_eq_bot] at bad; exact bad))

theorem fromValue_toValue (U : PosetRO P) : D.fromValue (D.toValue U) = U := by
  apply le_antisymm
  · intro p hp
    apply (regularize_roSet U p).mp
    intro q hq
    have h : D.image q ≤ D.toValue U :=
      (D.le_iff.mpr hq).trans ((D.mem_fromValue (D.toValue U) p).mp hp)
    have eq : D.image q = ⨆ t : {t : P // t ∈ roSet U}, D.image q ⊓ D.image t.val := by
      rw [← inf_iSup_eq]
      exact (inf_eq_left.mpr h).symm
    obtain ⟨t, ht⟩ :
        ∃ t : {t : P // t ∈ roSet U}, D.image q ⊓ D.image t.val ≠ ⊥ := by
      by_contra! no
      exact D.nonzero q (eq.trans (iSup_eq_bot.mpr no))
    obtain ⟨s, hs⟩ := D.dense ht
    exact ⟨s, D.le_iff.mp (hs.trans inf_le_left),
      (U : LowerSet P).lower (D.le_iff.mp (hs.trans inf_le_right)) t.property⟩
  · intro q hq
    exact (D.mem_fromValue (D.toValue U) q).mpr (D.image_le_toValue hq)

theorem monotone_toValue : Monotone D.toValue := by
  intro U V h
  exact iSup_le fun q => D.image_le_toValue (h q.property)

theorem monotone_fromValue : Monotone D.fromValue := by
  intro x y h q hq
  exact (D.mem_fromValue y q).mpr (((D.mem_fromValue x q).mp hq).trans h)

noncomputable def orderIso : PosetRO P ≃o B where
  toFun := D.toValue
  invFun := D.fromValue
  left_inv := D.fromValue_toValue
  right_inv := D.toValue_fromValue
  map_rel_iff' := by
    intro U V
    constructor
    · intro h
      exact (D.fromValue_toValue U) ▸ ((D.fromValue_toValue V) ▸ D.monotone_fromValue h)
    · exact fun h => D.monotone_toValue h

theorem fromValue_image (q : P) : D.fromValue (D.image q) = condition q := by
  apply le_antisymm
  · intro p h
    have hpq : p ≤ q := D.le_iff.mp ((D.mem_fromValue (D.image q) p).mp h)
    exact (condition_le_iff p (condition q)).mp (condition_mono hpq)
  · exact (condition_le_iff q (D.fromValue (D.image q))).mpr ((D.mem_fromValue (D.image q) q).mpr le_rfl)

theorem orderIso_condition (q : P) : D.orderIso (condition q) = D.image q := by
  change D.toValue (condition q) = D.image q
  rw [← D.fromValue_image q, D.toValue_fromValue]

end DenseROImage
end EastonGround

#print axioms EastonGround.DenseROImage.orderIso_condition
