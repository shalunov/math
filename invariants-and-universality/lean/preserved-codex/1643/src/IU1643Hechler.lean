import IU1643Extension

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL
variable {D : Book} {M : Set V} {G : Set P} (g : Ground D M G)

/-- For each ground ℵₙ the extension contains one catalog, indexed by
max(ℵ₂, ℵₙ₊₁), covering every subset represented in that very extension. -/
def ExtensionPowers : Prop :=
  ∀ n : ℕ, ∃ C ∈ extensionM g, ∀ Z ∈ extensionM g,
    ∃ j ∈ Trace M (H n), ∀ x ∈ Trace M (L n),
      πM M (encode _ x) ∈ Z ↔ πM M (coord n j x) ∈ C

theorem extension_powers (d : Domains M) (a : AllSubsets M G) : ExtensionPowers g := by
  intro n
  obtain ⟨C,hC,c⟩ := a n
  obtain ⟨Y,hY,t⟩ := from_ground_graph g (d.cols n) (d.catalogs n C hC)
  refine ⟨Y,hY,?_⟩
  intro Z hZ
  obtain ⟨R,hR,e⟩ := extension_graphs g (d.lower n) hZ
  obtain ⟨j,hj,f⟩ := c R hR
  refine ⟨j,hj,fun x hx => ?_⟩
  have h : coord n j x ∈ (imageV (H n)).prod (imageV (L n)) :=
    ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self _,ZFSet.mem_range_self _⟩
  rw [t (coord n j x) (pair_in g hj hx),and_iff_right h,holds_catalog,
      e (encode _ x) hx (ZFSet.mem_range_self x)]
  exact f x hx

/-- No relation in the extension which is single-valued on the
indicated ground carriers maps the lower one onto its successor. -/
def ExtensionCardinals : Prop :=
  ∀ n : ℕ, ∀ Z ∈ extensionM g, (∀ x ∈ Trace M (L n), ∀ y ∈ Trace M (L (n+1)),
    ∀ z ∈ Trace M (L (n+1)), πM M (entry x y) ∈ Z → πM M (entry x z) ∈ Z → y = z) →
    ∃ y ∈ Trace M (L (n+1)), ∀ x ∈ Trace M (L n), πM M (entry x y) ∉ Z

theorem extension_cardinals (d : Domains M) (a : AllMaps M G) : ExtensionCardinals g := by
  intro n Z hZ one
  obtain ⟨R,hR,e⟩ := extension_graphs g (d.maps n) hZ
  have eq (x : L n) (hx : x ∈ Trace M (L n)) (y : L (n+1)) (hy : y ∈ Trace M (L (n+1))) :
      πM M (entry x y) ∈ Z ↔ Holds G R (entry x y) :=
    e _ (pair_in g hx hy) (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self _,ZFSet.mem_range_self _⟩)
  obtain ⟨y,hy,u⟩ := a n R hR fun x hx y hy z hz h k =>
    one x hx y hy z hz ((eq x hx y hy).mpr h) ((eq x hx z hz).mpr k)
  exact ⟨y,hy,fun x hx m => u x hx ((eq x hx y hy).mp m)⟩

def combinedRule (D : Book) (a : GCH) (σ : Family D → I) (l : List V) : Set V :=
  realRule D σ l ∪ powerRule D a l ∪ rawRule D l ∪ mapRule D l ∪ extraRule l ∪ prodRule l

theorem combined_small (D : Book) (a : GCH) (σ : Family D → I) :
    FiniteArity (combinedRule D a σ) := fun l =>
  (((((small_realRule D σ l).union (small_powerRule D a l)).union
    (small_rawRule D l)).union (small_mapRule D l)).union (extra_small l)).union
    (Set.countable_singleton _)

def Realized (D : Book) : Prop :=
  Function.Surjective D ∧
  ∀ S : Set V, S.Countable → ∃ M G, ∃ h : Ground D M G,
    S ⊆ M ∧ Domains M ∧ IUActualGroundForcing.ModelsGround (world h) ∧
    IUActualGroundForcing.Generic (internal h) (filterM h) ∧
    world h ⊆ extensionM h ∧ IUActualGroundForcing.filterSet (internal h) (filterM h) ∈ extensionM h ∧
    ExtensionCardinals h ∧ ExtensionPowers h ∧ ExtensionBounds h

/-- Construct the ground, filter, evaluated extension and all three
relations simultaneously. The countable seed may be prescribed freely. -/
theorem hechler_realization (a : GCH) : ∃ D : Book, Realized D := by
  obtain ⟨D,onto⟩ := bookkeeping a
  have chooseD (F : Family D) := forces_large_b onto (label_card _).le F
  choose σ b using chooseD
  refine ⟨D,onto,?_⟩
  intro S hS
  obtain ⟨M,G,h,s,c⟩ := ground_with a D _ (combined_small D a σ) S hS
  have sub (l) (hl : elem M l) := c l hl
  simp only [combinedRule,Set.union_subset_iff] at sub
  have r : ClosedUnder M (realRule D σ) := fun l hl => (sub l hl).1.1.1.1.1
  have p : ClosedUnder M (powerRule D a) := fun l hl => (sub l hl).1.1.1.1.2
  have raw : ClosedUnder M (rawRule D) := fun l hl => (sub l hl).1.1.1.2
  have m : ClosedUnder M (mapRule D) := fun l hl => (sub l hl).1.1.2
  have d := domains (M := M) (fun l hl => (sub l hl).1.2) (fun l hl => (sub l hl).2)
  exact ⟨M,G,h,s,d,checked_fragment h,genericM h,ground_in_extension h,generic_in_extension h,
    extension_cardinals h d (all_maps h raw m),
    extension_powers h d (all_subsets h raw (trace_powers a h p)),
    extension_bounds h d (all_families h raw d.nat
      (trace_domination h σ (fun F => (b F).2) r))⟩

end
end InvariantsUniversality.FixedMoving.Iteration
