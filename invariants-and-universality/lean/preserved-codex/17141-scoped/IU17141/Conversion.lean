import IU17141.Plane
import IU17141.Euler
import IU17141.Mask
import IU17141.Connect

/-! The host conversion in Theorem 17.14.1, with no geometric hypotheses.
In particular the ordinary host need not be countable. -/

namespace PlanarHost
open SimpleGraph

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {D Δ : ℕ}

/-- The maximal number of outgoing edges for this guest class. -/
def slots (Δ : ℕ) : ℕ := if Δ ≤ 3 then 2 else 3

theorem slots_cases (Δ : ℕ) : slots Δ = 2 ∨ slots Δ = 3 := by
  unfold slots
  split <;> simp

theorem Planar.sparse (hp : Planar G) : Sparse G 3 := by
  apply eulerSparse
  intro U _ K emb conn size
  obtain ⟨F,_,hc⟩ := hp K emb conn size
  exact ⟨F,hc⟩

theorem Planar.oriented (hp : Planar G) (hb : Bounded G Δ) : Oriented G (slots Δ) := by
  apply orient hb
  unfold slots
  split
  · exact subcubic hb ‹Δ ≤ 3›
  · exact hp.sparse

def IsOrdinaryHost (H : SimpleGraph W) (Δ : ℕ) : Prop :=
  ∀ {X : Type u} [Countable X] (K : SimpleGraph X), Planar K → Bounded K Δ → Ordinary K H

def IsInducedHost (H : SimpleGraph W) (Δ : ℕ) : Prop :=
  ∀ {X : Type u} [Countable X] (K : SimpleGraph X), Planar K → Bounded K Δ → Nonempty (K ↪g H)

theorem IsInducedHost.extend {Z : Type*} {J : SimpleGraph Z}
    (h : IsInducedHost.{u,v} H Δ) (e : H ↪g J) : IsInducedHost.{u,_} J Δ := by
  intro X _ K hp hb
  obtain ⟨f⟩ := h K hp hb
  exact ⟨f.trans e⟩

/-- One fixed mask graph receives every guest, with no dependence on its orientation. -/
theorem conversion (hb : Bounded H D) (h : IsOrdinaryHost.{u,v} H Δ) :
    Bounded (maskGraph H (slots Δ)) (budget D (slots Δ)) ∧
    IsInducedHost.{u,v} (maskGraph H (slots Δ)) Δ := by
  refine ⟨maskBound hb, ?_⟩
  intro X _ K hp hg
  obtain ⟨f,hf⟩ := h K hp hg
  exact maskEmbed f hf (hp.oriented hg)

theorem cubic (D Δ : ℕ) : budget D (slots Δ) ≤ 20 * (1+D)^3 :=
  (budget_le (slots_cases Δ)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by have := slots_cases Δ; omega)))

theorem quadratic (D : ℕ) (h : Δ ≤ 3) : budget D (slots Δ) ≤ 20 * (1+D)^2 := by
  rw [slots, ite_eq_left h]
  exact budget_le (.inl rfl)

theorem subcubic_conversion (hb : Bounded H D) :
    Bounded (maskGraph H 2) (budget D 2) ∧
    ∀ {X : Type u} (K : SimpleGraph X), Bounded K 3 → Ordinary K H →
      Nonempty (K ↪g maskGraph H 2) := by
  refine ⟨maskBound hb, ?_⟩
  rintro X K hg ⟨e,he⟩
  exact maskEmbed e he (orient hg (subcubic hg le_rfl))

end PlanarHost
