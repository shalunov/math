import IU931HyperConfig
import IU931HyperPrune

/-! A live configuration only needs finite tables of output prefixes
on its finite input box. This supplies the countable family of tests
for simultaneous pruning even when the displayed maps are arbitrary. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open HKLTerminal Set MeasureTheory

universe u
variable {X : Type u}

private def padArity {n : ℕ} (d : Fin n → ℕ) : Baire :=
  fun j => if h : j < n then d ⟨j, h⟩ else 0

private abbrev PrefixTable {n : ℕ} (d : Fin n → ℕ) :=
  range (cutBox (padArity d) n) → Fin n → ℕ

private abbrev HyperKey :=
  Σ n : ℕ, Σ d : Fin n → ℕ, PrefixTable d × (Fin n → PrefixTable d)

private theorem countable_keys : Countable HyperKey := by
  have : ∀ n (d : Fin n → ℕ), Finite (range (cutBox (padArity d) n)) :=
    fun n d => (finite_cutBox (padArity d) n).to_subtype
  infer_instance

private def table {n : ℕ} (d : Fin n → ℕ) (p : Baire → Baire) : PrefixTable d :=
  fun x j => p x.val j.val

private theorem table_eq {n : ℕ} {d : Fin n → ℕ} {p p' : Baire → Baire}
    (hp : finiteRead (padArity d) n p) (hp' : finiteRead (padArity d) n p')
    (eq : table d p = table d p') (x : Baire) :
    cutOut n (p x) = cutOut n (p' x) := by
  rw [← read_cut hp x, ← read_cut hp' x]
  funext j
  by_cases hj : j < n
  · delta cutOut
    simp only [ite_eq_left hj]
    exact congrFun (congrFun eq ⟨_, mem_range_self x⟩) ⟨j, hj⟩
  · delta cutOut
    simp only [ite_eq_right hj]

private theorem config_arity {v : Baire → X} {e : ℕ → ℕ → Baire → ℕ → X}
    {b : ℕ → ℕ → Baire → Baire} {a a' : ℕ → ℕ} {n : ℕ}
    {p : Baire → Baire} {q : ℕ → Baire → Baire} {B : Set X}
    (eq : ∀ m < n, a m = a' m) (c : hyperConfig v e b a n p q B) :
    hyperConfig v e b a' n p q B := by
  have lift (f : Baire → Baire) (h : finiteRead a n f) : finiteRead a' n f := by
    intro x y he
    apply h
    intro j hj
    rw [eq j hj]
    exact he j hj
  refine ⟨lift p c.1, fun m hm => lift (q m) (c.2.1 m hm), c.2.2.1, ?_⟩
  intro m hm x i
  rw [← eq m hm]
  exact c.2.2.2 m hm x i

/-- The finite data come from a witnessing configuration, so the maps
used in the table comparison are known to factor through the input box. -/
theorem hyper_stable [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (H : ℕ → ∀ r : ℕ, Set (Fin (r+2) → X)) (ana : ∀ m r, AnalyticSet (H m r))
    (nc : ¬ HyperCover H) (v : Baire → X) (e : ℕ → ℕ → Baire → ℕ → X)
    (b : ℕ → ℕ → Baire → Baire) :
    ∃ B : Set X, MeasurableSet B ∧ B.Nonempty ∧
      ∀ (a : ℕ → ℕ) (n : ℕ) (p : Baire → Baire) (q : ℕ → Baire → Baire),
        hyperLive v e b a n p q B → ∀ i (S : Set X), AnalyticSet S →
          HyperIndependent (H i) S → hyperLive v e b a n p q (B \ S) := by
  have : Countable HyperKey := countable_keys
  let L (k : HyperKey) (B : Set X) := ∃ p q,
    hyperConfig v e b (padArity k.2.1) k.1 p q B ∧
      table k.2.1 p = k.2.2.1 ∧ ∀ m : Fin k.1, table k.2.1 (q m) = k.2.2.2 m
  have mono (k : HyperKey) (B C : Set X) (sub : B ⊆ C) : L k B → L k C := by
    rintro ⟨p, q, ⟨hp, hq, hv, he⟩, tp, tq⟩
    exact ⟨p, q, ⟨hp, hq, fun x => sub (hv x), he⟩, tp, tq⟩
  obtain ⟨B, mb, ne, keep⟩ := hyper_prune H ana nc L mono
  refine ⟨B, mb, ne, ?_⟩
  rintro a n p q ⟨P, Q, cfg, ep, eq⟩ i S hs ind
  let d : Fin n → ℕ := fun m => a m.val
  have ar : ∀ m < n, a m = padArity d m :=
    fun m hm => by simp only [padArity, dite_eq_left hm, d]
  have old := config_arity ar cfg
  let k : HyperKey := ⟨n, d, table d P, fun m => table d (Q m)⟩
  have live : L k B := ⟨P, Q, old, rfl, fun _ => rfl⟩
  obtain ⟨P', Q', new, tp, tq⟩ := keep k live i S hs ind
  refine ⟨P', Q', config_arity (fun m hm => (ar m hm).symm) new, ?_, ?_⟩
  · intro x
    exact (table_eq new.1 old.1 tp x).trans (ep x)
  · intro m hm x
    exact (table_eq (new.2.1 m hm) (old.2.1 m hm) (tq ⟨m, hm⟩) x).trans (eq m hm x)

end InvariantsUniversality.ProductsAndOrbit931
