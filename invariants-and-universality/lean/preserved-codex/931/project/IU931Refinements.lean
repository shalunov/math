import IU931LocalCovers
import IU931Mover
import IU931Schedule
import IU931Sparse

/-! Joint proof of the two refinements in Grebík §7. We thin the
distinguished coordinates once, satisfying both the Appendix B tests
on movers and the independent-cover tests with the same generic tail. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set
open JPCube (Cantor)

universe u w

variable {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]

theorem refine_indexed (li : ∀ g a b : G, dist (g*a) (g*b) = dist a b)
    (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    (ic : PropertyIC G X) (start : IndexedGZero G X) :
    ∃ (k l : ℕ → ℕ) (ψ : Cantor → X), (∀ i, {n | k n = i}.Infinite) ∧ StrictMono l ∧
      Continuous ψ ∧ refinedEdges k (delta G ∘ l) ψ ∧
      ∀ i, ∃ m, m ≤ l i ∧ ∀ c, HIndependent G i m (ψ '' initialCylinder k i c) := by
  obtain ⟨K,f,s,φ,cont,dense,edge⟩ := start
  have e (n : ℕ) (x y : Cantor) (pre : ∀ j < n, x j = s n j) (hx : x n = false)
      (hy : y n = true) (same : ∀ j, j ≠ n → x j = y j) : orbitRel G (φ x) (φ y) := by
    obtain ⟨g,_,he⟩ := (edge n x y pre hx hy same).1
    exact ⟨g, he⟩
  obtain ⟨α,U,M,N,op,hit,rich,test⟩ :=
    local_covers ic cont (prefix_orbit s e) K s dense
  obtain ⟨B,cube⟩ := sparse_cube α U op hit
  obtain ⟨k,kle,hk⟩ := exists_schedule
  let R (i n : ℕ) := K n = i ∧ ∀ j < n, s n j = α j
  let r (i : ℕ) := max i (f i) + 1
  let T (a n i : ℕ) := max (B a n) (N a n (r i))
  obtain ⟨a,l,ha,hl,level,sep,far,pivot⟩ := refine_schedule k kle R rich f M T
  let J (n : ℕ) := l (k n) + 1
  let t (n : ℕ) := a (n+1)-1
  have cut (n : ℕ) : N (a n) n (r (J n)) ≤ t n :=
    Nat.le_pred_of_lt ((le_max_right _ _).trans_lt (far n))
  obtain ⟨P,cp,preP,pair⟩ := cube a ha fun n => (le_max_left _ _).trans_lt (far n)
  refine ⟨k,l,φ ∘ P,hk,hl,cont.comp cp,?_,?_⟩
  · intro n c d hc hd eq
    obtain ⟨b,x,y,xU,yU,px,py,cx,dy,hx,hy,same⟩ := pair n c d hc hd eq
    obtain ⟨kn,sn⟩ := pivot n
    have step := edge (t n) x y (fun j hj => (px j hj).trans (sn j hj).symm) hx hy same
    change K (t n) = J n at kn
    rw [kn] at step
    have near := (test (a n) n (r (J n)) b).2
      x ⟨xU, fun j hj => px j (hj.trans_le (cut n))⟩
      y ⟨yU, fun j hj => py j (hj.trans_le (cut n))⟩
    simp only [Function.comp_apply, cx, dy]
    exact transfer_move li ri le_rfl (sep (k n)) step near
  · intro i
    refine ⟨M (a i) i,level i,?_⟩
    intro c
    obtain ⟨b,pb⟩ := preP i c
    apply (test (a i) i (r (J i)) b).1.mono _ le_rfl
    rintro _ ⟨d,hd,rfl⟩
    have hi : i ≤ Nat.nth (fun j => k j = i) 0 := by
      have he := Nat.nth_mem_of_infinite (p := fun j => k j = i) (hk i) 0
      exact he.ge.trans (kle _)
    obtain ⟨x,xU,px,dx⟩ := pb d fun j hj => hd j (hj.trans_le hi)
    exact ⟨x, ⟨xU,fun j hj => px j (hj.trans_le (cut i))⟩, congrArg φ dx.symm⟩

end InvariantsUniversality.ProductsAndOrbit931
