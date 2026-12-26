import IU931MoverCover
import IU931RefineData
import IU931Thin

/-! Simultaneous thinning for the mover tests and the independent covers.
First make all countably many choices locally uniform on one dense Gδ. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set
open JPCube (Cantor)

universe u w

variable {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]

theorem local_covers (ic : PropertyIC G X) {φ : Cantor → X} (cont : Continuous φ)
    (h : ∀ (a : ℕ) (x y : Cantor), (∀ j ≥ a, x j = y j) → orbitRel G (φ x) (φ y))
    (k : ℕ → ℕ) (s : ℕ → Cantor)
    (dense : ∀ (i a : ℕ) (x : Cantor), ∃ n ≥ a, k n = i ∧ ∀ j < a, s n j = x j) :
    ∃ (α : Cantor) (U : ℕ → Set Cantor) (M : ℕ → ℕ → ℕ) (N : ℕ → ℕ → ℕ → ℕ),
      (∀ n, IsOpen (U n)) ∧
      (∀ a (b : Cantor) n, (fun j => if j < a then b j else α j) ∈ U n) ∧
      (∀ i a, ∃ n ≥ a, k n = i ∧ ∀ j < n, s n j = α j) ∧
      ∀ a i r, ∀ b : Fin a → Bool,
        let D := {x ∈ ⋂ n, U n | ∀ j < N a i r, x j = α j}
        HIndependent G i (M a i) ((φ ∘ overwrite a b) '' D) ∧
        ∀ x ∈ D, ∀ y ∈ D, ∃ g g' : G, g • φ x = φ (overwrite a b x) ∧
          g' • φ y = φ (overwrite a b y) ∧ dist g g' < (1/2 : ℝ)^r := by
  choose A m ma cover ind using ic
  choose W bp wc close using mover_cover cont h
  let I := Σ a : ℕ, (Fin a → Bool) × ℕ × Bool
  let C (d : I) (j : ℕ) := if d.2.2.2 = true then W d.1 d.2.1 d.2.2.1 j
    else (φ ∘ overwrite d.1 d.2.1) ⁻¹' A d.2.2.1 j
  have bC : ∀ d j, BaireMeasurableSet (C d j) := by
    rintro ⟨a,b,i,e⟩ j
    cases e
    · exact ((ma i j).preimage (cont.comp (continuous_overwrite a b)).measurable).baireMeasurableSet
    · exact bp a b i j
  have cC : ∀ d x, ∃ j, x ∈ C d j := by
    rintro ⟨a,b,i,e⟩ x
    cases e
    · exact cover i (φ (overwrite a b x))
    · exact wc a b i x
  obtain ⟨α,U,op,hit,localC,rich⟩ := generic_thin C bC cC k s dense
  choose j N hj using localC
  have bound (a i : ℕ) : ∃ M, ∀ b : Fin a → Bool, m i (j ⟨a,b,i,false⟩) ≤ M := by
    obtain ⟨M,bM⟩ := Finite.bddAbove_range (fun b : Fin a → Bool => m i (j ⟨a,b,i,false⟩))
    exact ⟨M, fun b => bM (mem_range_self b)⟩
  have boundN (a i r : ℕ) : ∃ L, ∀ b : Fin a → Bool,
      max (N ⟨a,b,i,false⟩) (N ⟨a,b,r,true⟩) ≤ L := by
    obtain ⟨L,bL⟩ := Finite.bddAbove_range
      (fun b : Fin a → Bool => max (N ⟨a,b,i,false⟩) (N ⟨a,b,r,true⟩))
    exact ⟨L, fun b => bL (mem_range_self b)⟩
  choose M bm using bound
  choose L bl using boundN
  refine ⟨α,U,M,L,op,hit,rich,?_⟩
  intro a i r b D
  obtain ⟨hl,hr⟩ := max_le_iff.mp (bl a i r b)
  constructor
  · refine (ind i _).mono ?_ (bm a i b)
    rintro _ ⟨x,hx,rfl⟩
    exact hj ⟨a,b,i,false⟩ x hx.1 (fun t ht => hx.2 t (ht.trans_le hl))
  · have mem (x : Cantor) (hx : x ∈ D) : x ∈ W a b r (j ⟨a,b,r,true⟩) :=
      hj ⟨a,b,r,true⟩ x hx.1 (fun t ht => hx.2 t (ht.trans_le hr))
    exact fun x hx y hy => close a b r _ x (mem x hx) y (mem y hy)

end InvariantsUniversality.ProductsAndOrbit931
