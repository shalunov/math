import IU1643DThreshold

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P}
abbrev N (M : Set V) := node M (encode ℕ)

theorem refl_order (g : Ground D M G) (d : Domains M) (n m : ℕ) :
    ZFSet.pair (N M n) (N M m) ∈ πM M natOrder ↔ n ≤ m := by
  unfold N node
  rw [← π_pair g (d.nat n) (d.nat m),π_mem g (pair_in g (d.nat n) (d.nat m))]
  exact num_order n m

theorem real_projection (g : Ground D M G) (d : Domains M) {Y : V} (hy : Y ∈ extensionM g)
    {v : ℕ → ℕ} (read : ∀ n m, πM M (num n m) ∈ Y ↔ v n = m) :
    ∃ T ∈ extensionM g, BMap (rows M) (rows M) T ∧
      ∀ n m, ZFSet.pair (N M n) (N M m) ∈ T ↔ v n = m := by
  obtain ⟨R,hR,eq⟩ := extension_graphs g d.real hy
  obtain ⟨T,hT,s,t⟩ := extension_relation g (i := encode ℕ) (j := encode ℕ) d.real hR
  have e (n m : ℕ) : ZFSet.pair (N M n) (N M m) ∈ T ↔ v n = m :=
    (t _ (d.nat n) _ (d.nat m)).trans ((eq _ (pair_in g (d.nat n) (d.nat m))
      (span_mem _ _ n m)).symm.trans (read n m))
  refine ⟨T,hT,⟨s,?_⟩,e⟩
  intro x hx
  obtain ⟨n,_,rfl⟩ := lift_axis hx
  refine ⟨_,node_axis (d.nat (v n)),(e ..).mpr rfl,?_⟩
  intro z hz h
  obtain ⟨m,_,rfl⟩ := lift_axis hz
  exact congrArg (N M) ((e n m).mp h).symm

theorem read_row (g : Ground D M G) (d : Domains M) {Z : V}
    (f : FamilyOf (rows M) (cols M) Z) {x : A} (hx : x ∈ Trace M A) :
    ∃ u, UncollapsedGraph M Z x u ∧
      ∀ n m, recAt Z (node M (encode A) x) (N M n) (N M m) → u n = m := by
  have entry' (n : ℕ) : ∃ m, ∀ k, recAt Z (node M (encode A) x) (N M n) (N M k) ↔ m = k := by
    obtain ⟨y,hy,e,r⟩ := f.2 _ (node_axis (i := encode A) (x := x) hx) _ (node_axis (d.nat n))
    obtain ⟨m,_,rfl⟩ := lift_axis hy
    refine ⟨m,fun k => ⟨fun w => ?_,fun h => h ▸ e⟩⟩
    exact (encode ℕ).injective (π_inj g (d.nat m) (d.nat k)
      (r _ (node_axis (d.nat k)) w).symm)
  choose u hu using entry'
  refine ⟨u,?_,fun n m => (hu n m).mp⟩
  intro n m
  unfold key
  rw [π_pair g hx (pair_in g (d.nat n) (d.nat m)),π_pair g (d.nat n) (d.nat m)]
  exact hu n m

theorem extension_large (g : Ground D M G) (d : Domains M) (b : ExtensionBounds g) :
    LargeB (some (extensionM g)) (rows M) (cols M) (πM M natOrder) := by
  intro Z hZ f
  obtain ⟨Y,hY,v,r,bound⟩ := b Z hZ
  obtain ⟨T,hT,mT,eq⟩ := real_projection g d hY r
  refine ⟨T,hT,mT,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := lift_axis hz
  obtain ⟨u,a,s⟩ := read_row g d f (x := x) hx
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp (bound x hx _ a)
  refine ⟨_,node_axis (d.nat t),?_⟩
  intro i hi j hj k hk c y w
  obtain ⟨n,_,rfl⟩ := lift_axis hi
  obtain ⟨m,_,rfl⟩ := lift_axis hj
  obtain ⟨l,_,rfl⟩ := lift_axis hk
  apply (refl_order g d m l).mpr
  rw [← s _ _ y,← (eq n l).mp w]
  exact ht _ ((refl_order g d _ _).mp c)

end
end InvariantsUniversality.FixedMoving.Decoder
