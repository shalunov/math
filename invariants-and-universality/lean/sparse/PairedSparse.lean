module
public import SparseConnectedRealLower
public import SparseContextLower
public import SparseInternalInduced
public import SubdivisionEvenGeometry

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.BlockIncidence.InternalSparse.PairedSparse
open SimpleGraph UniformSubdivision
open OrdinaryBlocks InternalMetric InducedMetric ConnectedRealLower SparseContextLower

noncomputable section

def OrdinaryValencyCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : CappedGraph κ) => UnrootedValMode false G.val H.val) q

def ambientValencyNumber (κ : Cardinal.{u}) : Cardinal.{u} := sInf {q | OrdinaryValencyCover κ q}

theorem ambientValency_at_number (κ : Cardinal.{u}) :
    OrdinaryValencyCover κ (ambientValencyNumber κ) := by
  change ambientValencyNumber κ ∈ {q | OrdinaryValencyCover κ q}
  apply csInf_mem
  refine ⟨Cardinal.mk (CappedGraph κ),Set.univ,le_of_eq Cardinal.mk_univ,fun G => ?_⟩
  exact ⟨G,Set.mem_univ _,SimpleGraph.Embedding.refl,fun _ => rfl,fun ho => Bool.noConfusion ho⟩

def OrdinaryCappedCover {κ : Cardinal.{u}} (hκ : κ.IsSingular) (n : ℕ) (M : Bool)
    (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : OrdinarySparseBase κ) (H : CappedGraph κ) =>
    UnrootedValMode M (subdivideGraphCode hκ.aleph0_le n G.val.val) H.val) q

def OrdinaryArbitraryCover {κ : Cardinal.{u}} (hκ : κ.IsSingular) (n : ℕ) (M : Bool)
    (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : OrdinarySparseBase κ) (H : GraphCode κ) =>
    UnrootedValMode M (subdivideGraphCode hκ.aleph0_le n G.val.val) H) q

def InternalCover {κ : Cardinal.{u}} (hκ : κ.IsSingular) (n : ℕ) (M : Bool)
    (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : InternalSparseBase κ) =>
    UnrootedValMode M (subdivideGraphCode hκ.aleph0_le n G.val.val)
      (subdivideGraphCode hκ.aleph0_le n H.val.val)) q

def RestrictedArbitraryCover {κ : Cardinal.{u}} (hκ : κ.IsSingular) (n : ℕ) (M : Bool)
    (q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : InternalSparseBase κ) (H : GraphCode κ) =>
    UnrootedValMode M (subdivideGraphCode hκ.aleph0_le n G.val.val) H) q

theorem cofinal_budget_mono {A B : Type u} {R : A → B → Prop} {q t : Cardinal.{u}}
    (h : q ≤ t) (hq : CofinalAt R q) : CofinalAt R t := by
  obtain ⟨S,hS,hC⟩ := hq
  exact ⟨S,hS.trans h,hC⟩

theorem capped_to_arbitrary {κ : Cardinal.{u}} {hκ : κ.IsSingular} {n : ℕ} {M : Bool} {q : Cardinal.{u}}
    (h : OrdinaryCappedCover hκ n M q) : OrdinaryArbitraryCover hκ n M q :=
  cofinalAt_of_coding id Subtype.val (fun _ _ h => h) q h

theorem internal_to_restricted_arbitrary {κ : Cardinal.{u}} {hκ : κ.IsSingular} {n : ℕ}
    {M : Bool} {q : Cardinal.{u}} (h : InternalCover hκ n M q) :
    RestrictedArbitraryCover hκ n M q :=
  cofinalAt_of_coding id (fun H => subdivideGraphCode hκ.aleph0_le n H.val.val) (fun _ _ h => h) q h

theorem restriction_to_arbitrary {κ : Cardinal.{u}} {hκ : κ.IsSingular} {n : ℕ} {M : Bool}
    {q : Cardinal.{u}} (h : OrdinaryArbitraryCover hκ n M q) :
    RestrictedArbitraryCover hκ n M q :=
  cofinalAt_of_coding (fun G : InternalSparseBase κ =>
    (⟨G.val,G.property.1,G.property.2.1,G.property.2.2.1⟩ : OrdinarySparseBase κ))
    id (fun _ _ h => h) q h

theorem EarlierFinite.of_twoEarlier {X : Type u} {G : SimpleGraph X} (h : TwoEarlierOrder G) :
    EarlierFinite G := by
  obtain ⟨r,hr,hC⟩ := h
  refine ⟨r,hr,fun x => ?_⟩
  let : Finite ({y : X | G.Adj x y ∧ r y x} : Set X) := Cardinal.lt_aleph0_iff_finite.mp
    ((hC x).trans_lt (Cardinal.natCast_lt_aleph0 (n := 2)))
  exact Set.toFinite _

theorem sparse_ordinary_induced_upper_of_earlierFinite {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (n : ℕ) (hE : EarlierFiniteCover κ q) : OrdinaryCappedCover hκ n false q := by
  let A (G : OrdinarySparseBase κ) : EarlierFiniteGraph κ :=
    ⟨subdivideCappedGraph hκ.aleph0_le n G.val,EarlierFinite.of_twoEarlier
      (TwoEarlierOrder.ofIso (subdivideGraphCodeIso hκ.aleph0_le n G.val.val) (UniformSubdivision.two_earlier n))⟩
  exact cofinalAt_of_coding A id (fun _ _ h => h) q hE

/-- The arbitrary singular upper is unconditional and uses the actual
ordinary valency number, not the real cover budget. -/
theorem sparse_isometric_uppers_singular {κ : Cardinal.{u}} (hκ : κ.IsSingular) (n : ℕ) :
    OrdinaryCappedCover hκ n true (ambientValencyNumber κ) ∧
    InternalCover hκ n true (ambientValencyNumber κ) :=
  ⟨sparse_ordinary_subdivision_metric_upper (singular_aleph0_lt hκ) n (ambientValency_at_number κ),
    sparse_internal_subdivision_metric_upper hκ n (ambientValency_at_number κ)⟩

/-- The two independently decoded invariants already give the full lower
bound for the ordinary capped valency number, with no arithmetic inputs. -/
theorem sparse_both_le_ambient :
    max (sparseRealNumber (κω : Cardinal.{u})) (sparseTailNumber : Cardinal.{u}) ≤
      ambientValencyNumber κω := by
  let hκ : (κω : Cardinal.{u}).IsSingular := Cardinal.isSingular_aleph_omega0
  let h := internal_to_restricted_arbitrary (sparse_isometric_uppers_singular hκ 0).2
  exact max_le (sparse_internal_arbitrary_E_lower hκ 0 true h)
    (sparse_internal_arbitrary_C_lower 0 _ h)

theorem ambientValency_eq_max_of_cover
    (hV : OrdinaryValencyCover (κω : Cardinal.{u})
      (max (sparseRealNumber κω) sparseTailNumber)) :
    ambientValencyNumber (κω : Cardinal.{u}) = max (sparseRealNumber κω) sparseTailNumber :=
  le_antisymm (csInf_le (OrderBot.bddBelow _) hV) sparse_both_le_ambient

/-- Edition VII uni:val:sparse at every cover budget, after the two
adjacent numerical cover inputs. Keeps induced E and isometric v
distinct, and spells out both arbitrary-host conventions. -/
theorem sparse_paired_at_aleph_omega
    (hE : EarlierFiniteCover (κω : Cardinal.{u}) (sparseRealNumber κω))
    (hV : OrdinaryValencyCover (κω : Cardinal.{u})
      (max (sparseRealNumber κω) sparseTailNumber))
    (n : ℕ) (M : Bool) (q : Cardinal.{u}) :
    let hκ : (κω : Cardinal.{u}).IsSingular := Cardinal.isSingular_aleph_omega0
    let b := if M then ambientValencyNumber κω else sparseRealNumber κω
    (OrdinaryCappedCover hκ n M q ↔ b ≤ q) ∧
    (OrdinaryArbitraryCover hκ n M q ↔ b ≤ q) ∧
    (InternalCover hκ n M q ↔ b ≤ q) ∧
    (RestrictedArbitraryCover hκ n M q ↔ b ≤ q) := by
  dsimp only
  let hκ : (κω : Cardinal.{u}).IsSingular := Cardinal.isSingular_aleph_omega0
  let b := if M then ambientValencyNumber κω else sparseRealNumber κω
  have hl (h : RestrictedArbitraryCover hκ n M q) : b ≤ q := by
    have he := sparse_internal_arbitrary_E_lower hκ n M h
    cases M with
    | false => exact he
    | true =>
      dsimp [b]
      rw [ambientValency_eq_max_of_cover hV]
      exact max_le he (sparse_internal_arbitrary_C_lower n q h)
  have hu : OrdinaryCappedCover hκ n M b ∧ InternalCover hκ n M b := by
    cases M with
    | false => exact ⟨sparse_ordinary_induced_upper_of_earlierFinite hκ n hE,
        sparse_internal_subdivision_induced_upper_of_earlierFinite hκ n hE⟩
    | true => exact sparse_isometric_uppers_singular hκ n
  have huo (h : b ≤ q) : OrdinaryCappedCover hκ n M q := cofinal_budget_mono h hu.1
  have hui (h : b ≤ q) : InternalCover hκ n M q := cofinal_budget_mono h hu.2
  exact ⟨⟨fun h => hl (restriction_to_arbitrary (capped_to_arbitrary h)),huo⟩,
    ⟨fun h => hl (restriction_to_arbitrary h),fun h => capped_to_arbitrary (huo h)⟩,
    ⟨fun h => hl (internal_to_restricted_arbitrary h),hui⟩,
    ⟨hl,fun h => internal_to_restricted_arbitrary (hui h)⟩⟩

#print axioms sparse_ordinary_induced_upper_of_earlierFinite
#print axioms sparse_isometric_uppers_singular
#print axioms sparse_both_le_ambient
#print axioms ambientValency_eq_max_of_cover
#print axioms sparse_paired_at_aleph_omega

end
end IU.Root.BlockIncidence.InternalSparse.PairedSparse
