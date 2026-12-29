import G53Paths

noncomputable section
open Weiss
namespace G53

universe u
variable {X : Type u} [MulAction Γ X]

/-- Along a word starting in the invariant set, the generator hypotheses
are only applied to points of that set. -/
theorem path_capture_on (U : Set X) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (R : ℕ → Γ → X → Prop)
    (capture : ∀ s : Γ, (s = a ∨ s = b ∨ s = c ∨ s = d) → ∀ x ∈ U, ∃ m, ∀ n ≥ m, R n s x)
    (x : X) (hx : x ∈ U) (g : Γ) : ∃ m, ∀ n ≥ m, Path (R n) x g := by
  refine generated (P:=fun h => ∃ m, ∀ n ≥ m, Path (R n) x h) ⟨0,fun _ _ => .nil⟩ ?_ g
  rintro s hs t ⟨m,p⟩
  obtain ⟨k,e⟩ := capture s hs (t • x) (inv t x hx)
  exact ⟨max m k,fun n hn => (p n ((le_max_left m k).trans hn)).add
    (e n ((le_max_right m k).trans hn))⟩

variable [MeasurableSpace X] [StandardBorelSpace X]

/-- The Borel exhaustion agrees with the restricted orbit relation on U
and has singleton classes on its complement. -/
theorem path_exhaustion_on (act : Weiss.BorelAction Γ X)
    (U : Set X) (mbU : MeasurableSet U) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (R : ℕ → Γ → X → Prop) (mb : ∀ n s, Weiss.Borel (R n s))
    (symm : ∀ n s x, R n s x → R n s⁻¹ (s • x))
    (fin : ∀ n x, ((fun g : Γ => g • x) '' {g | Path (R n) x g}).Finite)
    (capture : ∀ s : Γ, (s = a ∨ s = b ∨ s = c ∨ s = d) → ∀ x ∈ U, ∃ m, ∀ n ≥ m, R n s x) :
    Weiss.HyperfiniteOn (Weiss.Orbit Γ : X → X → Prop) U := by
  refine Hyperfinite.of_eventual (fun n => On (Path.Related (R n)) U) ?_ ?_ ?_
  · intro n
    have h := Path.finiteBorel act (mb n) (symm n) (fin n)
    refine ⟨on_equiv h.equiv U,on_borel h.borel mbU,fun x => (h.finite x).subset ?_⟩
    rintro _ (rfl | ⟨_,_,p⟩)
    · exact h.equiv.refl x
    · exact p
  · rintro _ x y (rfl | ⟨hx,hy,g,_,e⟩)
    · exact .inl rfl
    · exact .inr ⟨hx,hy,g,e⟩
  · rintro x _ (rfl | ⟨hx,hy,g,rfl⟩)
    · exact ⟨0,fun _ _ => .inl rfl⟩
    · obtain ⟨m,p⟩ := path_capture_on U inv R capture x hx g
      exact ⟨m,fun n hn => .inr ⟨hx,hy,g,p n hn,rfl⟩⟩

end G53
