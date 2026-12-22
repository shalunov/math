module
public import EarlierFiniteBudget
public import PairedSparse

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse.PairedAligned

open IU.ValencyUpper IU.ValencyUpper.EarlierFiniteBudget
open SparseContextLower ConnectedRealLower PairedSparse InducedMetric

noncomputable section

abbrev alephOmega : Cardinal.{u} := ℵ_ (Ordinal.omega0 : Ordinal.{u})

def threshold (k : ℕ) : Cardinal.{u} := ℵ_ ((k+1 : ℕ) : Ordinal.{u})

theorem threshold_lt (k : ℕ) : threshold.{u} k < alephOmega :=
  Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)

theorem thresholds_cofinal (d : Cardinal.{u}) (hd : d < alephOmega) :
    ∃ k, d ≤ threshold k := by
  obtain ⟨i,hi⟩ := omegaScale_of_lt hd 0
  exact ⟨i.down,by simpa [threshold,omegaScale,Nat.add_comm] using hi.le⟩

theorem aligned_range (k : ℕ) :
    Set.range (entryScale (κ := alephOmega) (k := threshold.{u} k)) = Set.range (omegaScale.{u} k) :=
  (entryScale_range alephOmega (threshold k)).trans (omegaScale_range k).symm

theorem omegaScale_mem_flat (k : ℕ) (i : ULift.{u} ℕ) :
    omegaScale k i ∈ Set.range (entryScale (κ := alephOmega) (k := threshold k)) := by
  rw [aligned_range k]
  exact ⟨i,rfl⟩

def indexFlat (k : ℕ) (i : ULift.{u} ℕ) : SuccessorEntry (alephOmega : Cardinal.{u}) (threshold k) :=
  (omegaScale_mem_flat k i).choose

theorem indexFlat_scale (k : ℕ) (i : ULift.{u} ℕ) :
    entryScale (indexFlat k i) = omegaScale k i :=
  (omegaScale_mem_flat k i).choose_spec

def indexEquiv (k : ℕ) : ULift.{u} ℕ ≃ SuccessorEntry (alephOmega : Cardinal.{u}) (threshold k) :=
  Equiv.ofBijective (indexFlat k) ⟨fun i j h => omegaScale_injective k
    ((indexFlat_scale k i).symm.trans ((congrArg entryScale h).trans (indexFlat_scale k j))),
    fun j => by
      have h : entryScale j ∈ Set.range (entryScale (κ := alephOmega) (k := threshold k)) := ⟨j,rfl⟩
      rw [aligned_range k] at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,entryScale_injective ((indexFlat_scale k i).trans hi)⟩⟩

theorem fiberEq (k : ℕ) (i : ULift.{u} ℕ) :
    omegaScale k i = entryScale (indexEquiv k i) := (indexFlat_scale k i).symm

def indexFiber (k : ℕ) (i : ULift.{u} ℕ) :
    GraphCode (omegaScale k i) ≃ GraphCode (entryScale (indexEquiv k i)) :=
  Equiv.cast (congrArg GraphCode (fiberEq k i))

theorem cast_GraphCode_le {a b : Cardinal.{u}} (h : a = b) (X Y : GraphCode b) :
    (Equiv.cast (congrArg GraphCode h)).symm X ≤ (Equiv.cast (congrArg GraphCode h)).symm Y ↔ X ≤ Y := by
  subst b
  rfl

def tailEquiv (k : ℕ) : OrdinaryWrhoTuple (alephOmega : Cardinal.{u}) (threshold k) ≃o OmegaTuple k where
  toEquiv := ((indexEquiv k).piCongr (indexFiber k)).symm
  map_rel_iff' := by
    intro X Y
    change (∀ i, (((indexEquiv k).piCongr (indexFiber k)).symm X) i ≤
         (((indexEquiv k).piCongr (indexFiber k)).symm Y) i) ↔ ∀ j, X j ≤ Y j
    simp only [Equiv.piCongr_symm_apply]
    have h (i : ULift.{u} ℕ) :
        (indexFiber k i).symm (X (indexEquiv k i)) ≤ (indexFiber k i).symm (Y (indexEquiv k i)) ↔
        X (indexEquiv k i) ≤ Y (indexEquiv k i) :=
      cast_GraphCode_le (fiberEq k i) _ _
    exact ⟨fun H j => by obtain ⟨i,rfl⟩ := (indexEquiv k).surjective j; exact (h i).mp (H i),
      fun H i => (h i).mpr (H (indexEquiv k i))⟩

theorem tailInf_eq :
    ordinaryWrhoTailMinimum (alephOmega : Cardinal.{u}) = (sparseTailNumber : Cardinal.{u}) := by
  apply le_antisymm
  · apply le_ciInf
    intro k
    let i : Set.Iio (alephOmega : Cardinal.{u}) := ⟨threshold k,threshold_lt k⟩
    exact (ciInf_le' (fun i : Set.Iio (alephOmega : Cardinal.{u}) => Order.cof (OrdinaryWrhoTuple alephOmega i.val)) i).trans_eq
      (OrderIso.cof_congr (tailEquiv k))
  · obtain ⟨j,hj⟩ := ordinaryWrhoTailMinimum_attained (alephOmega : Cardinal.{u})
      Cardinal.isSingular_aleph_omega0.pos
    obtain ⟨k,hk⟩ := thresholds_cofinal j.val j.property
    have hCov := (orderCof_le_iff_cofinalAt _).mp hj.le
    have hn := (orderCof_le_iff_cofinalAt _).mpr (ordinaryWrhoTail_cover_restrict hk hCov)
    exact (sparseTail_le k).trans ((OrderIso.cof_congr (tailEquiv k)).symm.trans_le hn)

theorem exact_E_in_prefixed : InducedMetric.EarlierFiniteCover (alephOmega : Cardinal.{u})
    (sparseRealNumber alephOmega) := by
  have h := finiteEarlier_E_aleph_omega BinaryCode.{u} binaryCode_card
  change CofinalAt
    (fun (G : EarlierFiniteCapped (alephOmega : Cardinal.{u})) (H : WrhoCappedCode (alephOmega : Cardinal.{u})) =>
      ∃ f : G.val.val.graph ↪g H.val.graph, PreservesValency G.val.val.graph H.val.graph f)
    (sparseRealNumber alephOmega) at h
  exact cofinalAt_of_coding (fun G : EarlierFiniteGraph (alephOmega : Cardinal.{u}) =>
    (⟨G.val,G.property⟩ : EarlierFiniteCapped (alephOmega : Cardinal.{u})))
    (fun H : WrhoCappedCode (alephOmega : Cardinal.{u}) => (⟨H.val,H.property⟩ : CappedGraph alephOmega))
    (fun _ _ ⟨f,hf⟩ => ⟨f,hf,fun hn => Bool.noConfusion hn⟩) _ h

theorem exceptional_count {V : Type u} (G : SimpleGraph V) :
    Cardinal.mk (UpperWrhoExceptional G) ≤ Cardinal.mk V := by
  let C (x : V) : Set V := {y | (countableDegreeGraph G).Reachable x y}
  have hSet : UpperWrhoExceptional G ⊆ Set.range C := by
    rintro T ⟨⟨x,_,h⟩,_⟩
    exact ⟨x,h.symm⟩
  exact (Cardinal.mk_le_mk_of_subset hSet).trans Cardinal.mk_range_le

theorem exact_V_in_prefixed :
    OrdinaryValencyCover (alephOmega : Cardinal.{u}) (max (sparseRealNumber alephOmega) sparseTailNumber) := by
  have h := wrho_aleph_omega_internal_cover (alephOmega : Cardinal.{u}) BinaryCode.{u} binaryCode_card le_rfl
  rw [tailInf_eq,max_comm] at h
  change CofinalAt
    (fun (G : WrhoGuestCode (alephOmega : Cardinal.{u}) alephOmega) (H : WrhoCappedCode (alephOmega : Cardinal.{u})) =>
      ∃ f : G.val.graph ↪g H.val.graph, PreservesValency G.val.graph H.val.graph f)
    (max (sparseRealNumber alephOmega) sparseTailNumber) at h
  exact cofinalAt_of_coding (fun G : CappedGraph (alephOmega : Cardinal.{u}) =>
    (⟨G.val,G.property,(exceptional_count _).trans G.val.cardVertsLe⟩ :
      WrhoGuestCode (alephOmega : Cardinal.{u}) alephOmega))
    (fun H : WrhoCappedCode (alephOmega : Cardinal.{u}) => (⟨H.val,H.property⟩ : CappedGraph alephOmega))
    (fun _ _ ⟨f,hf⟩ => ⟨f,hf,fun hn => Bool.noConfusion hn⟩) _ h

/-- Edition VII, uni:val:sparse: exact paired joint numbers for every L≥2
at aleph_omega, in each of the four stated capped/arbitrary conventions. -/
theorem uni_val_sparse (n : ℕ) (M : Bool) (q : Cardinal.{u}) :
    let hκ : (alephOmega : Cardinal.{u}).IsSingular := Cardinal.isSingular_aleph_omega0
    let b := if M then ambientValencyNumber alephOmega else sparseRealNumber alephOmega
    (OrdinaryCappedCover hκ n M q ↔ b ≤ q) ∧
    (OrdinaryArbitraryCover hκ n M q ↔ b ≤ q) ∧
    (InternalCover hκ n M q ↔ b ≤ q) ∧
    (RestrictedArbitraryCover hκ n M q ↔ b ≤ q) :=
  sparse_paired_at_aleph_omega exact_E_in_prefixed exact_V_in_prefixed n M q

/-- Both clauses of the complete numbered result: the arbitrary-singular
isometric upper and the paired exact ℵω numbers, including arbitrary-host
lower bounds and the same-class restricted assertion. -/
theorem uni_val_sparse_full :
    (∀ (κ : Cardinal.{u}) (hκ : κ.IsSingular) (n : ℕ),
      OrdinaryCappedCover hκ n true (ambientValencyNumber κ) ∧
      InternalCover hκ n true (ambientValencyNumber κ)) ∧
    (∀ (n : ℕ) (M : Bool) (q : Cardinal.{u}),
      let hκ : (alephOmega : Cardinal.{u}).IsSingular := Cardinal.isSingular_aleph_omega0
      let b := if M then ambientValencyNumber alephOmega else sparseRealNumber alephOmega
      (OrdinaryCappedCover hκ n M q ↔ b ≤ q) ∧
      (OrdinaryArbitraryCover hκ n M q ↔ b ≤ q) ∧
      (InternalCover hκ n M q ↔ b ≤ q) ∧
      (RestrictedArbitraryCover hκ n M q ↔ b ≤ q)) :=
  ⟨fun _ hκ n => sparse_isometric_uppers_singular hκ n, uni_val_sparse⟩

#print axioms uni_val_sparse_full
#print axioms tailInf_eq
#print axioms exact_E_in_prefixed
#print axioms exact_V_in_prefixed
#print axioms uni_val_sparse

end
end IU.Root.BlockIncidence.InternalSparse.PairedAligned
