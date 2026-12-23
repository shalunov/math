module
public import OmittedGroupGraphReadExact

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGroup

open IU.Root.Ch17.JointGroups
open scoped Cardinal
noncomputable section

theorem pooled_carrier_le {I : Type u} {C : Cardinal.{u}}
    (A : I → Type u) (hC : ℵ₀ ≤ C) (hI : #I ≤ C) (hA : ∀ i, #(A i) ≤ C) :
    #(Σ i, A i) ≤ C := by
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ #I * (⨆ i, #(A i)) := Cardinal.sum_le_mk_mul_iSup _
    _ ≤ C * C := mul_le_mul' hI (ciSup_le' hA)
    _ = C := Cardinal.mul_eq_self hC

abbrev ReceiverPool {I : Type u} (K : Cardinal.{u}) (A : I → Type u) :=
  K.ord.ToType ⊕ (Σ i, A i)

theorem receiverPool_card {I : Type u} {K : Cardinal.{u}} (A : I → Type u)
    (hK : ℵ₀ ≤ K) (hI : #I ≤ K) (hA : ∀ i, #(A i) ≤ K) :
    #(ReceiverPool K A) = K := by
  have h := pooled_carrier_le A hK hI hA
  rw [Cardinal.mk_sum]
  simp only [Cardinal.lift_id, Cardinal.mk_ord_toType]
  rw [Cardinal.add_eq_max hK, max_eq_left h]

def receiverTag {I : Type u} (K : Cardinal.{u}) {A : I → Type u} (i : I) :
    A i → ReceiverPool K A := fun x => .inr ⟨i, x⟩

/-- The relation is the disjoint sum of all actual noncommutation relations.
The padding side contributes no true tests. -/
def pooledNoncommutation {I : Type u} (K : Cardinal.{u}) (A : I → Type u)
    [∀ i, Group (A i)] (x y : ReceiverPool K A) : Prop :=
  ∃ (i : I) (a b : A i), receiverTag K i a = x ∧ receiverTag K i b = y ∧ ¬Commute a b

theorem pooledNoncommutation_at {I : Type u} (K : Cardinal.{u}) (A : I → Type u)
    [∀ i, Group (A i)] (i : I) (a b : A i) :
    pooledNoncommutation K A (receiverTag K i a) (receiverTag K i b) ↔ ¬Commute a b := by
  constructor
  · rintro ⟨j, x, y, h₁, h₂, h⟩
    have e : (⟨j, x⟩ : Σ i, A i) = ⟨i, a⟩ := Sum.inr.inj h₁
    have ej : j = i := congrArg Sigma.fst e
    subst j
    have ex : x = a := eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h₁)).2
    have ey : y = b := eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h₂)).2
    simpa only [ex, ey] using h
  · intro h
    exact ⟨i, a, b, rfl, rfl, h⟩

structure GroupShape {S : Type u} [Group S] (theta : Cardinal.{u}) (p : ℕ) : Prop where
  card : #S = theta
  locallyFinite : GroupLocallyFinite S
  classTwo : ClassTwo S
  exponent : ExponentDivides (if p = 2 then 4 else p) S
  derivedCard : #(commutator S) ≤ p

theorem one_central_element_killed_by_small_receivers {delta K : Cardinal.{u}}
    (hdelta : ℵ₀ ≤ delta) (hK : K = 2 ^ delta) (hsing : K.IsSingular)
    {p : ℕ} (hp : Nat.Prime p) {I : Type u} (A : I → Type u) [∀ i, Group (A i)]
    (hI : #I ≤ K) (hA : ∀ i, #(A i) ≤ K) :
    ∃ (S : Type u) (inst : Group S), letI := inst
      GroupShape (S := S) (Order.succ K.ord.cof) p ∧
        ∃ z : S, z ∈ Subgroup.center S ∧ orderOf z = p ∧
          ∀ (i : I) (f : S →* A i), f z = 1 := by
  classical
  obtain ⟨V, G, hV, ⟨c⟩, homit⟩ :=
    OmittedGraph.binary_host_omits_bipartite_graph hdelta hK hsing
      (receiverPool_card A hsing.aleph0_le hI hA) (pooledNoncommutation K A)
  have hVac : ℵ₀ ≤ #V := by
    rw [hV]
    have hcof : delta < K.ord.cof := by
      rw [hK]
      exact Cardinal.lt_cof_ord_power hdelta Cardinal.one_lt_two
    exact hdelta.trans (hcof.le.trans (Order.le_succ _))
  let _ : Infinite V := Cardinal.infinite_iff.mpr hVac
  let t := GraphPair p G
  refine ⟨PairingGroup t, inferInstance,
    ⟨(omitted_pair_card_of_infinite hp t).trans hV, omitted_pair_locally_finite hp t,
      PairingGroup.classTwo, omitted_pair_exponent hp t, omitted_pair_derived_card hp t⟩,
    distinguished t, distinguished_central t, distinguished_order hp t, ?_⟩
  intro i f
  by_contra hz
  apply homit
  refine ⟨fun v => receiverTag K i (f (graphPoint p c v)), fun x y => ?_⟩
  rw [pooledNoncommutation_at]
  exact graph_read_through_retaining_hom c f hz x y

end
end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.one_central_element_killed_by_small_receivers
