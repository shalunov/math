import StageCodes1639
import IU1637Interpretation
import IU1637RetainedNames

/-! §16.3.9. The actual chain of complete Boolean subalgebras for
initial columns of Add(ω,κ⁺), with dense union. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal EastonGround IU1637 IU1637Cohen
namespace IU1639
universe u
variable {κ : Cardinal.{u}}

def initialCoords (i : Stage κ) : Set (Stage κ × Carrier ℵ₀) := {x | x.1 < i}

abbrev AddStage (i : Stage κ) := PosetRO (Retained ℵ₀ (initialCoords i))

abbrev AddFull (κ : Cardinal.{u}) := PosetRO (AddPoset ℵ₀ (Order.succ κ))

/-- Interpretation in the full Cohen completion. The donor's quotient
adjunction gives arbitrary meets and its interpretation lemma gives joins. -/
def addStageMap (i : Stage κ) : CompleteLatticeHom (AddStage i) (AddFull κ) where
  toFun := interpret {p | Retains (initialCoords i) p}
  map_sSup' s := by
    rw [sSup_image', sSup_eq_iSup']
    exact interpret_iSup (complete_retained le_rfl (initialCoords i)) _
  map_sInf' s := by
    have gc : GaloisConnection (quotientPossible {p : AddPoset ℵ₀ (Order.succ κ) |
        Retains (initialCoords i) p}) (interpret _) :=
      quotient_adjunction (complete_retained le_rfl (initialCoords i))
    exact gc.u_sInf_eq_sInf_image

theorem addStageMap_injective (i : Stage κ) : Function.Injective (addStageMap i) :=
  interpret_injective (complete_retained le_rfl (initialCoords i))

/-- Every condition whose graph is retained has supported Boolean value.
The positive and negative bit tests both reflect actual graph membership. -/
private theorem supported_principal {i : Stage κ} {p : AddPoset ℵ₀ (Order.succ κ)}
    (hp : Retains (initialCoords i) p) : Supported (initialCoords i) (condition p) := by
  intro q hq
  apply condition_mono
  rintro ⟨x,b⟩ hb
  refine ⟨?_, hp ⟨(x,b), hb, rfl⟩⟩
  cases b with
  | false => exact (bit_false_iff le_rfl q x).mp (hq.trans (bit_false hb))
  | true => exact (bit_true_iff le_rfl q x).mp (hq.trans (bit_true hb))

theorem addStage_mono (κ : Cardinal.{u}) :
    Monotone fun i : Stage κ => Set.range (addStageMap i) := by
  rintro i j hij _ ⟨w,rfl⟩
  have hs : Supported (initialCoords i) (addStageMap i w) := by
    change Supported _ (interpret {p | Retains (initialCoords i) p} w)
    unfold interpret
    exact Supported.iSup le_rfl fun q => supported_principal q.val.property
  exact readable_of_supported le_rfl
    (hs.mono (show initialCoords i ⊆ initialCoords j from fun _ hx => lt_of_lt_of_le hx hij))

/-- Each nonzero regular open contains a basic condition. Its finite
domain lies below one bound on the first coordinate. -/
theorem addStage_dense (hk : ℵ₀ ≤ κ) (z : AddFull κ) (hz : z ≠ ⊥) :
    ∃ i : Stage κ, ∃ w : AddStage i, addStageMap i w ≠ ⊥ ∧ addStageMap i w ≤ z := by
  have hex : ∃ p : AddPoset ℵ₀ (Order.succ κ), condition p ≤ z := by
    by_contra hn
    exact hz (bot_unique (fun p hp => (hn ⟨p,(condition_le_iff _ _).mpr hp⟩).elim))
  obtain ⟨p,hp⟩ := hex
  obtain ⟨i,hi⟩ := bounded hk (p.small.le.trans hk) (fun x => x.val.1)
  have hret : Retains (initialCoords i) p := fun x hx => hi ⟨x,hx⟩
  obtain ⟨w,hw⟩ := readable_of_supported le_rfl (supported_principal hret)
  change addStageMap i w = condition p at hw
  exact ⟨i, w, hw.symm ▸ IU1637Cohen.positive p, hw.trans_le hp⟩

end IU1639
#print axioms IU1639.addStageMap
#print axioms IU1639.addStageMap_injective
#print axioms IU1639.addStage_mono
#print axioms IU1639.addStage_dense
