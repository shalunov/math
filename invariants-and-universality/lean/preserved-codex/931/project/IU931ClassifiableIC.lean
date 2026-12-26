import IU931ICBranch
import IU931FanSparse
import IU931FanUniform
import IU931FanPivot
import IU931FanBinary

/-! Grebík §6 for the actual orbit relation. The two turbulence
arguments apply to the same sparse subfan and the same classifier. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Function OrbitCompact HKLColoring

universe u w
variable {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
  [IsTopologicalGroup G] {X : Type u} [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

theorem classifiable_ic
    (li : ∀ g a b : G, dist (g*a) (g*b) = dist a b)
    (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (classif : Classifiable (orbitRel G (X := X))) : PropertyIC G X := by
  let : CompleteSpace G := tsi_complete li ri
  by_contra nic
  obtain ⟨k,a,s,φ,cφ,rich,edges⟩ := tree_of_not_ic bor nic
  have fo := fan_prefix_orbit edges
  obtain ⟨α,U,L,op,hit,late,tests⟩ := fan_local bor cφ fo rich
  obtain ⟨t,F,ρ,ht,cF,tail,fork,join⟩ := fan_sparse α U L op hit late
  let ψ := φ ∘ F
  have cψ : Continuous ψ := cφ.comp cF
  have edge (n : ℕ) (x : Fan (a ∘ t)) (h : ∀ j < n, x j = ρ j) :
      (fun i => ψ (update x n i)) ∈ HChain G k n ((a ∘ t) n) := by
    apply HChain_antitone k _ (ht.id_le n)
    change (fun i => φ (F (update x n i))) ∈ HChain G k (t n) (a (t n))
    simp only [fork n x h]
    exact edges _ _
  have test (n : ℕ) (b c d e : Fan (a ∘ t))
      (bc : ∀ j < n, b j = c j) (de : ∀ j < n, d j = e j)
      (bd : ∀ j ≥ n, b j = d j) (ce : ∀ j ≥ n, c j = e j) :
      gapTest G n (ψ b) (ψ d) (ψ c) (ψ e) := by
    obtain ⟨p,w,v,x,y,hx,hy,l,r,hb,hd,hc,he⟩ := join n b c d e bc de bd ce
    simp only [ψ,comp_apply,hb,hd,hc,he]
    exact tests p n w v x y hx hy l r
  obtain ⟨P,T⟩ := fan_uniform li ri ψ test
  obtain ⟨x,y,small,ne⟩ := thinned_turbulence bor ri classif ψ cψ ρ edge P
  exact ne (thinned_binary bor ri classif ψ cψ
    (fun n b c eq => fo (t n) (F b) (F c) (tail n b c eq)) P T ρ x y small)

end InvariantsUniversality.ProductsAndOrbit931
