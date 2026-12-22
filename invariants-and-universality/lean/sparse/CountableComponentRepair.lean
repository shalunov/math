module

public import FiniteBottomStarCorrection

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N V : Type u} {κ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ ℵ₀) {G : SimpleGraph V} (e : G ↪g D.graph)
variable (hLabel : ∀ y, D.label (e y) = valency G y) (hEdge : GuestEdgeGuard D e)

/-- The low graph in Wρ masks adjacencies outside the vertices of
countable-or-finite *whole-guest* degree. -/
def countableDegreeGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ valency G x ≤ ℵ₀ ∧ valency G y ≤ ℵ₀
  symm.symm := by
    rintro x y ⟨h,hx,hy⟩
    exact ⟨G.symm.symm _ _ h,hy,hx⟩
  loopless.irrefl := by
    rintro x ⟨h,_,_⟩
    exact G.loopless.irrefl _ h

include hLabel hEdge

theorem countableDegree_edge_entry {x y : V}
    (h : (countableDegreeGraph G).Adj x y) : D.entry (e x) = D.entry (e y) := by
  rcases lt_trichotomy (D.entry (e x)) (D.entry (e y)) with ht | he | ht
  · have hL := hEdge h.1 ht
    exact ((D.theta_lt_entry (e y)).not_ge
      (hL.trans ((hLabel x).le.trans h.2.1))).elim
  · exact he
  · have hL := hEdge (G.symm.symm _ _ h.1) ht
    exact ((D.theta_lt_entry (e x)).not_ge
      (hL.trans ((hLabel y).le.trans h.2.2))).elim

theorem countableDegree_component_entry {x y : V}
    (h : (countableDegreeGraph G).Reachable x y) : D.entry (e x) = D.entry (e y) := by
  have hR := (SimpleGraph.reachable_iff_reflTransGen x y).mp h
  clear h
  induction hR with
  | refl => rfl
  | tail _ h ih => exact ih.trans (countableDegree_edge_entry D e hLabel hEdge h)

/-- On the eligible vertices, the literal Wρ components coincide with
the rank-aleph-zero entry components; no components are lost by splitting
the guest by entry. -/
theorem countableDegree_component_eq (x : V) :
    {y | (countableDegreeGraph G).Reachable x y} = rankComponent D e (bottomRank D) x := by
  have hR := bottomRank_value D
  ext y
  constructor
  · intro h
    have hR' := (SimpleGraph.reachable_iff_reflTransGen x y).mp h
    clear h
    induction hR' with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail y z hy hz ih =>
      have hY : D.entry (e y) = D.entry (e x) :=
        (countableDegree_component_entry D e hLabel hEdge
          ((SimpleGraph.reachable_iff_reflTransGen x y).mpr hy)).symm
      have hZ := (countableDegree_edge_entry D e hLabel hEdge hz).symm.trans hY
      have hgy : D.g (e y) ≤ (bottomRank D).value :=
        (max_le le_rfl ((hLabel y).le.trans hz.2.1)).trans_eq hR.symm
      have hgz : D.g (e z) ≤ (bottomRank D).value :=
        (max_le le_rfl ((hLabel z).le.trans hz.2.2)).trans_eq hR.symm
      exact ih.trans (SimpleGraph.Adj.reachable
        (show (boundedEntryGraph D e (D.entry (e x)) (bottomRank D).value).Adj y z from
          ⟨hz.1,⟨hY,hgy⟩,⟨hZ,hgz⟩⟩))
  · intro h
    refine (SimpleGraph.Reachable.mono' (G := boundedEntryGraph D e (D.entry (e x)) (bottomRank D).value)
      (G' := countableDegreeGraph G) ?_) x y h
    intro u v huv
    exact ⟨huv.1,
      (hLabel u).symm.le.trans (((le_max_right _ _).trans huv.2.1.2).trans_eq hR),
      (hLabel v).symm.le.trans (((le_max_right _ _).trans huv.2.2.2).trans_eq hR)⟩

omit hLabel hEdge

def visibleNames (b : Cardinal.{u}) := {z : N | D.entry z ≤ b}

def visibleGuest (b : Cardinal.{u}) := {x : V | D.entry (e x) ≤ b}

def visibleEmbedding (b : Cardinal.{u}) :
    G.induce (visibleGuest D e b) ↪g D.graph.induce (visibleNames D b) where
  toFun x := ⟨e x.val,x.property⟩
  inj' := fun _ _ h => Subtype.ext (e.injective (congrArg (fun z : visibleNames D b => z.val) h))
  map_rel_iff' := e.map_adj_iff

theorem visibleGuest_valency_le (b : Cardinal.{u}) (x : visibleGuest D e b) :
    valency (G.induce (visibleGuest D e b)) x ≤ valency G x.val := by
  let f (y : (G.induce (visibleGuest D e b)).neighborSet x) : G.neighborSet x.val :=
    ⟨y.val.val,y.property⟩
  exact Cardinal.mk_le_of_injective (f := f) (fun _ _ h => Subtype.ext
    (Subtype.ext (congrArg (fun y : G.neighborSet x.val => y.val) h)))

include hEdge

/-- Cross-entry guarding ensures the literal full neighbor shell, not just
the within-component adjacency, is through the component's entry. -/
theorem component_shell_visible (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :
    rankComponent D e (bottomRank D) x ∪ boundary (G := G) (rankComponent D e (bottomRank D) x) ⊆
      visibleGuest D e (D.entry (e x)) := by
  intro y hy
  rcases hy with hy | hy
  · exact (rankComponent_entry D e (bottomRank D) x hx y hy).le
  · obtain ⟨z,hzy⟩ := Set.mem_iUnion.mp hy
    have he := rankComponent_entry D e (bottomRank D) x hx z.val z.property
    have hz := (guestComponent_eligible D e ⟨rfl,hx⟩ z.property).2
    change D.entry (e y) ≤ D.entry (e x)
    by_contra! h
    have hL := hEdge hzy (he.trans_lt h)
    have hrb : (bottomRank D).value < D.entry (e x) := (bottomRank_value D).symm ▸ D.theta_lt_entry (e x)
    exact ((hrb.trans h).not_ge (hL.trans ((le_max_right _ _).trans hz)))

include hLabel

/-- On every Wρ component with only finitely many finite-degree vertices,
one of the precompiled finite repairs still contains the entire required
name shell and is exact on every finite-degree star. This is a statement
about the full original guest stars, not their degrees in the low graph. -/
theorem finite_component_bottom_repair (x : V) (hx : D.g (e x) ≤ (bottomRank D).value)
    (hFinite : {y | y ∈ rankComponent D e (bottomRank D) x ∧ valency G y < ℵ₀}.Finite)
    (A : Set (SmallSubset (visibleNames D (D.entry (e x))) ℵ₀))
    (hA : ∀ s : SmallSubset (visibleNames D (D.entry (e x))) ℵ₀, ∃ t ∈ A, s.val ⊆ t.val) :
    ∃ t ∈ finiteRepairFamily (D.graph.induce (visibleNames D (D.entry (e x)))) A,
      e '' (rankComponent D e (bottomRank D) x ∪ boundary (G := G) (rankComponent D e (bottomRank D) x)) ⊆
        Subtype.val '' t.val ∧
      ∀ y ∈ rankComponent D e (bottomRank D) x, valency G y < ℵ₀ →
        (Subtype.val '' t.val) ∩ D.graph.neighborSet (e y) = e '' G.neighborSet y := by
  classical
  let b := D.entry (e x)
  let K := rankComponent D e (bottomRank D) x
  let S := K ∪ boundary (G := G) K
  let e' := visibleEmbedding D e b
  have hS : S ⊆ visibleGuest D e b := component_shell_visible D e hEdge x hx
  have hCount : Cardinal.mk S ≤ ℵ₀ :=
    (guestComponent_boundary_card D e (x := x) (b := b) (r := (bottomRank D).value)
      (bottomRank_value D).ge hLabel ⟨rfl,hx⟩).trans_eq (bottomRank_value D)
  let f (y : S) : visibleNames D b := ⟨e y.val,hS y.property⟩
  let req : SmallSubset (visibleNames D b) ℵ₀ := ⟨Set.range f,Cardinal.mk_range_le.trans hCount⟩
  let F₀ : Set (visibleGuest D e b) := {y | y.val ∈ K ∧ valency G y.val < ℵ₀}
  have hF₀ : F₀.Finite := hFinite.preimage Subtype.val_injective.injOn
  let F := hF₀.toFinset
  have hF (y : visibleGuest D e b) (hy : y ∈ F) : valency (G.induce (visibleGuest D e b)) y < ℵ₀ :=
    (visibleGuest_valency_le D e b y).trans_lt ((hF₀.mem_toFinset.mp hy).2)
  have hRange : req.val ⊆ Set.range e' := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨y.val,hS y.property⟩,rfl⟩
  have hStars (y : visibleGuest D e b) (hy : y ∈ F) :
      e' '' (G.induce (visibleGuest D e b)).neighborSet y ⊆ req.val := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z.val,Or.inr (Set.mem_iUnion.mpr ⟨⟨y.val,(hF₀.mem_toFinset.mp hy).1⟩,hz⟩)⟩,rfl⟩
  obtain ⟨t,ht,hAll,hExact⟩ := finiteRepair_catalogue_for_guest e' A hA F hF req hRange hStars
  refine ⟨t,ht,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨f ⟨y,hy⟩,hAll ⟨⟨y,hy⟩,rfl⟩,rfl⟩
  · intro y hy hyl
    let y' : visibleGuest D e b := ⟨y,hS (Or.inl hy)⟩
    have hy' : y' ∈ F := hF₀.mem_toFinset.mpr ⟨hy,hyl⟩
    have h := hExact y' hy'
    ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hwAdj⟩
      have hh : w ∈ t.val ∩ (D.graph.induce (visibleNames D b)).neighborSet (e' y') :=
        ⟨hw,hwAdj⟩
      rw [h] at hh
      obtain ⟨u,hu,hu'⟩ := hh
      exact ⟨u.val,hu,congrArg (fun r : visibleNames D b => r.val) hu'⟩
    · rintro ⟨u,hu,rfl⟩
      have hv : u ∈ S := Or.inr (Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hu⟩)
      let u' : visibleGuest D e b := ⟨u,hS hv⟩
      have hh : e' u' ∈ e' '' (G.induce (visibleGuest D e b)).neighborSet y' :=
        ⟨u',hu,rfl⟩
      rw [← h] at hh
      exact ⟨⟨e' u',hh.1,rfl⟩,e.map_adj_iff.mpr hu⟩

end
#print axioms countableDegree_component_eq
#print axioms finite_component_bottom_repair
end IU.ValencyUpper

