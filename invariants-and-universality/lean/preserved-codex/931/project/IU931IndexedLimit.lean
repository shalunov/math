import DenseParity
import JPCube

/-! Indexed Miller diagrams. The public fusion theorem treats each birth
through its own continuous decoder, independently of parity. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open HKLTerminal HKLOrdinal HKLFusion
open JPCube (Cantor)

universe u

/-- Realize all one-bit edges with the specified head and a common tail. -/
theorem indexed_limit {X : Type u} [TopologicalSpace X] [T2Space X]
    (D : Diagram X) (point : Continuous D.point) (edge : ∀ n, Continuous (D.edge n))
    (p : ∀ n, Global n) (step : ∀ n, OneStep (p n) (p (n+1)))
    (live : ∀ n, ∃ l : Local D n, l.toGlobal = p n)
    (s : ℕ → Cantor) (heads : ∀ n i, D.head n i = cut (s n) n) :
    ∃ φ : Cantor → X, Continuous φ ∧ ∀ (n : ℕ) (x y : Cantor),
      (∀ j < n, x j = s n j) → x n = false → y n = true →
      (∀ j, j ≠ n → x j = y j) → (φ x,φ y) ∈ Set.range (D.edge n) := by
  -- The initial state imposes no restriction on the class or live set.
  let : MeasurableSpace X := borel X
  let st := initial (⊤ : Setoid X) ∅
  choose l hl using live
  have adm (n : ℕ) : Admissible (p n) st.coarse st.live (l n) := by
    rw [← hl n]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial, fun _ => trivial⟩
  let run : FusionInput D st := ⟨p, l, step, adm,
    fun n ht => ht (p (n+1)) (step n) (l (n+1)) (adm (n+1))⟩
  obtain ⟨f⟩ := exists_fused point edge run
  refine ⟨D.point ∘ f.vertex, point.comp f.vertexContinuous, ?_⟩
  intro n x y hx xf yt same
  have read (i : Bool) (z : Cantor) (h : ∀ j < n, z j = s n j) (hi : z n = i) :
      branch D n i (shift (n+1) z) = z := by
    apply prefixed_shift_of_cut
    rw [cut, heads, (cut_eq_cut_iff _ _ _).mpr h, hi]
  have tails : shift (n+1) x = shift (n+1) y :=
    funext fun j => same (n+1+j) (by omega)
  have hy (j : ℕ) (hj : j < n) : y j = s n j := (same j hj.ne).symm.trans (hx j hj)
  refine ⟨f.wire n (shift (n+1) x), ?_⟩
  rw [f.edge_eq, read false x hx xf, tails, read true y hy yt]
  rfl

/-- Enumerate all row and finite word pairs, allowing the chosen occurrence
to be at least the length of the prescribed prefix. -/
theorem rich_labels : ∃ (k : ℕ → ℕ) (s : ℕ → Cantor),
    ∀ i a (x : Cantor), ∃ n ≥ a, k n = i ∧ ∀ j < a, s n j = x j := by
  let T := ℕ × (Σ n, Word n)
  let : Nonempty T := ⟨(0, ⟨0,()⟩)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat T
  let k (n : ℕ) := (e (Nat.unpair n).1).1
  let fill (z : T) := prefixed z.2.2 (fun _ => false)
  let s (n : ℕ) := fill (e (Nat.unpair n).1)
  refine ⟨k,s,?_⟩
  intro i a x
  obtain ⟨r, hr⟩ := he (i, ⟨a, cut x a⟩)
  refine ⟨Nat.pair r a, Nat.right_le_pair r a, ?_, (cut_eq_cut_iff _ _ _).mp ?_⟩
  · simp only [k, Nat.unpair_pair, hr]
  · simp only [s, Nat.unpair_pair, hr]
    exact cut_prefixed (cut x a) (fun _ => false)

end InvariantsUniversality.ProductsAndOrbit931
