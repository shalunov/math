import IU1637Binary
import IU1637Ordinal

/-!
# Host and probe names on a common retained order

First fix the host support and the retained order interpreting its matrix.
For each typed probe map a single larger order interprets both names.
The comparison takes place at all checked pairs and all ordinal labels.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u
namespace IU1637.Normal
open Cardinal Order Set EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632

variable {P : Type u} [Preorder P] {ρ θ κ : Cardinal.{u}}
  {W : Words P ρ θ} {X : Name (PosetRO P)} {S : Set (Word ρ θ)}

/-- Both retained host codes are valid relation names. The probe name
on the larger order is typed on the whole Boolean algebra. -/
structure NamedRetention (κ : Cardinal.{u}) (W : Words P ρ θ) (X : Name (PosetRO P))
    (S : Set (Word ρ θ)) : Prop where
  small : #S ≤ κ
  host : ∃ Q : Set P, Complete Q ∧
    (∃ Xq : Name (PosetRO (↥Q)), valid κ Xq = ⊤ ∧
      ∀ k l, interpret Q (matrix κ Xq k l) = matrix κ X k l) ∧
    Split W S Q ∧
    ∀ F : Name (PosetRO P), typed (Carrier ρ) κ F = ⊤ →
      ∃ U : Set (Word ρ θ), #U ≤ ρ ∧
        ∃ D : Set P, Q ⊆ D ∧ Complete D ∧
          (∃ Xd : Name (PosetRO (↥D)), valid κ Xd = ⊤ ∧
            ∀ k l, interpret D (matrix κ Xd k l) = matrix κ X k l) ∧
          (∃ Fd : Name (PosetRO (↥D)), typed (Carrier ρ) κ Fd = ⊤ ∧
            ∀ (r : Carrier ρ) (l : Carrier κ),
              interpret D (labelCell Fd r l) = labelCell F r l) ∧
          Split W (S ∪ U) D

/-- A single retained relation name packages all the retained entries. -/
theorem retained_matrix_iff (Q : Set P) (A : Table P κ) :
    (∃ Y : Name (PosetRO (↥Q)), valid κ Y = ⊤ ∧
      ∀ k l, interpret Q (matrix κ Y k l) = A k l) ↔
    ∀ k l, Readable Q (A k l) := by
  constructor
  · rintro ⟨Y, _, hY⟩ k l
    exact ⟨matrix κ Y k l, hY k l⟩
  · intro h
    choose B hB using h
    obtain ⟨Y, hv, he⟩ := matrix_code B
    exact ⟨Y, hv, by rw [he]; exact hB⟩

theorem named_retention_iff (hκ : ℵ₀ ≤ κ) :
    NamedRetention κ W X S ↔ Retention W (matrix κ X) S := by
  constructor
  · rintro ⟨small, Q, hQ, hX, hs, probe⟩
    refine ⟨small, Q, hQ, (retained_matrix_iff Q _).mp hX, hs, ?_⟩
    intro G
    obtain ⟨F, hf, he⟩ := labels_graph G
    obtain ⟨U, hu, D, hsub, hD, hx, ⟨Fd, _, hfd⟩, split⟩ := probe F hf
    exact ⟨U, hu, D, hsub, hD, (retained_matrix_iff D _).mp hx,
      fun r l => ⟨labelCell Fd r l, (hfd r l).trans (he r l)⟩, split⟩
  · rintro ⟨small, Q, hQ, hX, hs, probe⟩
    refine ⟨small, Q, hQ, (retained_matrix_iff Q _).mpr hX, hs, ?_⟩
    intro F hf
    obtain ⟨G, hg⟩ := local_labels hκ hf.ge
    simp only [top_inf_eq] at hg
    obtain ⟨U, hu, D, hsub, hD, hx, hc, split⟩ := probe G
    obtain ⟨g, he⟩ := retained_labels hD G hc
    obtain ⟨Fd, hfd, hd⟩ := labels_graph g
    refine ⟨U, hu, D, hsub, hD, (retained_matrix_iff D _).mpr hx, ⟨Fd, hfd, ?_⟩, split⟩
    intro r l
    exact (congrArg (interpret D) (hd r l)).trans ((he r l).trans (hg r l))

/-- The initial order is fixed even before the condition and the locally
typed probe map are specified. Only the probe comparison is restricted to p. -/
theorem local_named_retention (hκ : ℵ₀ ≤ κ) (h : NamedRetention κ W X S) :
    #S ≤ κ ∧ ∃ Q : Set P, Complete Q ∧
      (∃ Xq : Name (PosetRO (↥Q)), valid κ Xq = ⊤ ∧
        ∀ k l, interpret Q (matrix κ Xq k l) = matrix κ X k l) ∧
      Split W S Q ∧
      ∀ (p : PosetRO P) (F : Name (PosetRO P)), p ≤ typed (Carrier ρ) κ F →
        ∃ U : Set (Word ρ θ), #U ≤ ρ ∧
          ∃ D : Set P, Q ⊆ D ∧ Complete D ∧
            (∃ Xd : Name (PosetRO (↥D)), valid κ Xd = ⊤ ∧
              ∀ k l, interpret D (matrix κ Xd k l) = matrix κ X k l) ∧
            (∃ Fd : Name (PosetRO (↥D)), typed (Carrier ρ) κ Fd = ⊤ ∧
              ∀ (r : Carrier ρ) (l : Carrier κ),
                p ⊓ interpret D (labelCell Fd r l) = p ⊓ labelCell F r l) ∧
            Split W (S ∪ U) D := by
  obtain ⟨Q, hQ, hX, hs, probe⟩ := h.host
  refine ⟨h.small, Q, hQ, hX, hs, ?_⟩
  intro p F hf
  obtain ⟨G, hg⟩ := local_labels hκ hf
  obtain ⟨F', hf', he⟩ := labels_graph G
  obtain ⟨U, hu, D, hsub, hD, hx, ⟨Fd, hfd, hd⟩, split⟩ := probe F' hf'
  refine ⟨U, hu, D, hsub, hD, hx, ⟨Fd, hfd, ?_⟩, split⟩
  intro r l
  rw [hd, he, hg]

end IU1637.Normal
