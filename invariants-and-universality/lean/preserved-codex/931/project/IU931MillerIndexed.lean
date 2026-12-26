import IU931IndexedPath

/-! Miller's indexed graph alternative. Delete empty initial intervals
before coding the edges. The labels and the distinguished words are
the same for every graph in the output. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set HKLTerminal MeasureTheory
open JPCube (Cantor)

universe u
variable {X : Type u}

def IndexedHom (R : ℕ → ℕ → Set (X × X)) [TopologicalSpace X] : Prop :=
  ∃ (k f : ℕ → ℕ) (s : ℕ → Cantor) (φ : Cantor → X), Continuous φ ∧
    (∀ (i a : ℕ) (x : Cantor), ∃ n ≥ a, k n = i ∧ ∀ j < a, s n j = x j) ∧
    ∀ (n : ℕ) (x y : Cantor), (∀ j < n, x j = s n j) → x n = false →
      y n = true → (∀ j, j ≠ n → x j = y j) → (φ x,φ y) ∈ R (k n) (f (k n))

theorem indexed_alternative [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (R : ℕ → ℕ → Set (X × X)) (ana : ∀ i j, AnalyticSet (R i j)) (inc : ∀ i, Monotone (R i)) :
    IndexColor R ∨ IndexedHom R := by
  classical
  refine or_iff_not_imp_left.mpr fun nc => ?_
  have nodes (i : ℕ) : ∃ j, (R i j).Nonempty := by
    by_contra! hn
    apply nc
    refine ⟨fun t => {x | t = i},fun _ _ _ => 0,fun t => ?_,
      fun x => ⟨i,rfl⟩,fun _ _ => measurable_const,?_⟩
    · by_cases h : t = i <;> simp [h]
    · intro t j x hx y _ h
      change t = i at hx
      subst t
      simp [hn j] at h
  choose l hl using nodes
  have codes (i j : ℕ) : ∃ e : Baire → X × X, Continuous e ∧ range e = R i (l i + j) := by
    have h := ana i (l i + j)
    rw [AnalyticSet] at h
    exact h.resolve_left ((hl i).mono (inc i (Nat.le_add_right _ _))).ne_empty
  choose e ce re using codes
  obtain ⟨p,_⟩ := hl 0
  have hv : ∃ v : Baire → X, Continuous v ∧ range v = univ := by
    have h := (MeasurableSet.univ (α := X)).analyticSet
    rw [AnalyticSet] at h
    exact h.resolve_left (show (univ : Set X).Nonempty from ⟨p.1,mem_univ _⟩).ne_empty
  obtain ⟨v,cv,onto⟩ := hv
  obtain ⟨k,s,rich⟩ := rich_labels
  let d : Indexed.Code X := ⟨k,s,v,e⟩
  have sur : Function.Surjective k := by
    intro i
    obtain ⟨n,_,hn,_⟩ := rich i 0 (fun _ => false)
    exact ⟨n,hn⟩
  have mon (i : ℕ) : Monotone (fun j => range (e i j)) := by
    intro j t h
    dsimp only
    rw [re,re]
    exact inc i (Nat.add_le_add_left h _)
  have no : ¬ IndexColor (fun i j => range (e i j)) := by
    rintro ⟨B,c,mb,hb,mc,color⟩
    apply nc
    refine ⟨B,c,mb,hb,mc,?_⟩
    intro i j x hx y hy h
    apply color i j x hx y hy
    dsimp only
    rw [re]
    exact inc i (Nat.le_add_left _ _) h
  obtain ⟨f,φ,cφ,hom⟩ := Indexed.continuous_branch d cv ce onto sur mon no
  refine ⟨k,fun i => l i + f i,s,φ,cφ,rich,?_⟩
  intro n x y h hx hy eq
  rw [← re]
  exact hom n x y h hx hy eq

end InvariantsUniversality.ProductsAndOrbit931
