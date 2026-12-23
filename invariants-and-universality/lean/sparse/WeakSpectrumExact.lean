module

public import SparseAligned
public import SubdivisionEvenGeometry

@[expose] public section

open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse.WeakSpectrum

open ConnectedRealLower InducedMetric
noncomputable section

abbrev alephOmegaBound : Cardinal.{u} := PairedAligned.alephOmega

abbrev Eomega : Cardinal.{u} := sparseRealNumber alephOmegaBound

def WeakAllCover (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : CappedGraph (alephOmegaBound : Cardinal.{u})) =>
    WeakValencyEmbedding G.val.graph H.val.graph) q

/-- Here n denotes the uniform edge length n+2. -/
def UniformInducedCover (n : ℕ) (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : CappedGraph (alephOmegaBound : Cardinal.{u})) =>
    InducedValencyEmbedding
      (subdivideGraphCode Cardinal.isSingular_aleph_omega0.aleph0_le n G.val).graph
      H.val.graph) q

theorem cover_budget_mono {X Y : Type u} {R : X → Y → Prop}
    {p q : Cardinal.{u}} (hpq : p ≤ q) (h : CofinalAt R p) : CofinalAt R q := by
  obtain ⟨S,hS,hCov⟩ := h
  exact ⟨S,hS.trans hpq,hCov⟩

/-- The ray-packet obstruction uses actual finite-star saturation and permits
an arbitrary host with at most κ vertices. -/
theorem weak_arbitrary_E_lower {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (h : CofinalAt (fun (G : CappedGraph κ) (H : GraphCode κ) =>
      WeakValencyEmbedding G.val.graph H.graph) q) :
    sparseRealNumber κ ≤ q := by
  let encode (S : CodePacket κ) : CappedGraph κ :=
    (sparse_ray_packet_received hκ S).choose.val
  let decode (H : GraphCode κ) : CodePacket κ :=
    ⟨RealizedRayCodes (finiteGraph H.graph),
      (mk_realizedRayCodes_le _).trans H.cardVertsLe⟩
  apply sparseRealNumber_le
  refine cofinalAt_of_coding encode decode ?_ q h
  intro S H hGH
  exact (sparse_ray_packet_received hκ S).choose_spec _ _ hGH

theorem earlierFinite_of_twoEarlier {V : Type u} {G : SimpleGraph V}
    (h : TwoEarlierOrder G) : EarlierFinite G := by
  obtain ⟨R,hR,hFew⟩ := h
  refine ⟨R,hR,fun x => ?_⟩
  exact @Set.toFinite V {y | G.Adj x y ∧ R y x}
    (Cardinal.lt_aleph0_iff_finite.mp
      ((hFew x).trans_lt (Cardinal.natCast_lt_aleph0 (n := 2))))

theorem earlierFinite_subdivide {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (n : ℕ) (G : GraphCode κ) :
    EarlierFinite (subdivideGraphCode hκ n G).graph :=
  earlierFinite_of_twoEarlier
    ((UniformSubdivision.two_earlier (G := G.graph) n).ofIso
      (subdivideGraphCodeIso hκ n G))

theorem earlier_to_uniform (n : ℕ) {q : Cardinal.{u}}
    (h : EarlierFiniteCover (alephOmegaBound : Cardinal.{u}) q) :
    UniformInducedCover n q := by
  let hκ : (alephOmegaBound : Cardinal.{u}).IsSingular :=
    Cardinal.isSingular_aleph_omega0
  refine cofinalAt_of_coding
    (fun G : CappedGraph (alephOmegaBound : Cardinal.{u}) =>
      (⟨subdivideCappedGraph hκ.aleph0_le n G,
        earlierFinite_subdivide hκ.aleph0_le n G.val⟩ :
        EarlierFiniteGraph (alephOmegaBound : Cardinal.{u})))
    id ?_ q h
  rintro G H ⟨f,hf,_⟩
  exact ⟨f,hf⟩

theorem weak_iff_uniform (n : ℕ) (q : Cardinal.{u}) :
    WeakAllCover q ↔ UniformInducedCover n q := by
  let hκ : (alephOmegaBound : Cardinal.{u}).IsSingular :=
    Cardinal.isSingular_aleph_omega0
  exact (uniform_subdivision_joint_weak_induced hκ.aleph0_le n
    (fun G : CappedGraph (alephOmegaBound : Cardinal.{u}) => G.val) q).1

theorem weakAll_E_lower {q : Cardinal.{u}} (h : WeakAllCover q) :
    Eomega ≤ q := by
  apply weak_arbitrary_E_lower Cardinal.isSingular_aleph_omega0
  exact cofinalAt_of_coding id
    (fun H : CappedGraph (alephOmegaBound : Cardinal.{u}) => H.val)
    (fun _ _ he => he) q h

theorem weakAll_E : WeakAllCover (Eomega : Cardinal.{u}) :=
  (weak_iff_uniform 0 Eomega).mpr
    (earlier_to_uniform 0 PairedAligned.exact_E_in_prefixed)

theorem weakAll_iff (q : Cardinal.{u}) : WeakAllCover q ↔ Eomega ≤ q :=
  ⟨weakAll_E_lower, fun h => cover_budget_mono h weakAll_E⟩

theorem uniformInduced_iff (n : ℕ) (q : Cardinal.{u}) :
    UniformInducedCover n q ↔ Eomega ≤ q :=
  (weak_iff_uniform n q).symm.trans (weakAll_iff q)

theorem earlierFinite_iff (q : Cardinal.{u}) :
    EarlierFiniteCover (alephOmegaBound : Cardinal.{u}) q ↔ Eomega ≤ q :=
  ⟨fun h => (uniformInduced_iff 0 q).mp (earlier_to_uniform 0 h),
    fun h => cover_budget_mono h PairedAligned.exact_E_in_prefixed⟩

/-- Theorem 17.4.5 (uni:val:weak-spectrum), with all three exact cover
budgets at aleph_omega. Every host is strictly capped, and the second
clause quantifies over all uniform lengths L=n+2. -/
theorem uni_val_weak_spectrum (q : Cardinal.{u}) :
    (WeakAllCover q ↔ Eomega ≤ q) ∧
    (∀ n : ℕ, UniformInducedCover n q ↔ Eomega ≤ q) ∧
    (EarlierFiniteCover (alephOmegaBound : Cardinal.{u}) q ↔ Eomega ≤ q) :=
  ⟨weakAll_iff q, fun n => uniformInduced_iff n q, earlierFinite_iff q⟩

#print axioms uni_val_weak_spectrum

end
end IU.Root.BlockIncidence.InternalSparse.WeakSpectrum
