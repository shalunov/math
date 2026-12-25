import Rebase
import Realize

/-! The countable saturation step used for `ind:thm:class`,
Independent-Classes.tex, lines 60–66, in an ultrapower presentation. -/

open Filter

namespace IU.Ch5

/-- An ultrapower with the usual pointwise semantics of all named
relations realizes the countable diagrams required by `rebase`. -/
theorem rich_of_ultrapower {M I base : Type} [Nonempty base] (T : Theory M I)
    (rep : (ℕ → base) → M) (onto : Function.Surjective rep)
    (los : ∀ (α : Type) [Finite α] (P : (α → M) → Prop), P ∈ T.D α →
      ∃ P₀ : (α → base) → Prop, ∀ x : α → ℕ → base,
        P (rep ∘ x) ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), P₀ (fun a => x a n)) :
    Rich T := by
  intro c K _ A _ P v hP h
  obtain ⟨w, rfl⟩ := onto c
  choose P₀ h₀ using fun k => los _ _ (hP k)
  let test (k : K) (p : Unit → base) (x : ℕ → base) := P₀ k (plug (p ()) (x ∘ v k))
  have pointwise (k : K) (y : ℕ → ℕ → base) :
      P k (plug (rep w) ((rep ∘ y) ∘ v k)) ↔
        ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), test k (fun _ => w n) (fun j => y j n) := by
    have lhs : rep ∘ plug w (y ∘ v k) = plug (rep w) ((rep ∘ y) ∘ v k) := by
      funext a
      cases a <;> rfl
    have rhs (n : ℕ) : (fun a => plug w (y ∘ v k) a n) =
        plug (w n) ((fun j => y j n) ∘ v k) := by
      funext a
      cases a <;> rfl
    simpa only [lhs, rhs, test] using h₀ k (plug w (y ∘ v k))
  have fs (s : Finset K) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∃ x, ∀ k ∈ s, test k (fun _ => w n) x := by
    obtain ⟨x, hx⟩ := h s
    choose y hy using fun j => onto (x j)
    have eq : rep ∘ y = x := funext hy
    rw [← eq] at hx
    have joint : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        ∀ k ∈ s, test k (fun _ => w n) (fun j => y j n) :=
      s.eventually_all.mpr fun k hk => (pointwise k y).mp (hx k hk)
    exact joint.mono fun n hn => ⟨fun j => y j n, hn⟩
  obtain ⟨y, hy⟩ := realizeOver (fun _ : Unit => w) test fs
  exact ⟨rep ∘ y, fun k => (pointwise k y).mpr (hy k)⟩

end IU.Ch5

#print axioms IU.Ch5.rich_of_ultrapower
