import MBV.FilTrace
import MBV.FilEmbed
import MBV.FilLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true

/-- One fixed receiving name, its actual root reads, and all versions
of the number used by the singular product. -/
def OneValency (P : Type u) [Preorder P] (l : Levels ρ) (k : Cardinal.{u})
    (hr : ℵ₀ ≤ ρ) : Prop :=
  (∃ Y : Name (PosetRO P), ValReceiver l Y ∧ FilteredReceiver l k hr Y ∧ AssignedReceiver l k Y) ∧
  (∀ c : PosetRO P, c ≠ ⊥ → namedValNumber l c = 1) ∧
  (∀ p : P, valNumber l p = 1) ∧ globalValNumber (P := P) l = 1

theorem single_receiver (hr : ρ.IsSingular) (ne : Nonempty P) {α : Ordinal.{u}}
    (he : ℵ_ α = ρ) (hi : α.card + ℵ₀ < k) (hk : k < ρ) (hs : ∃ a, k = succ a)
    (mt : MenuTail P ρ (α.card + ℵ₀) k)
    (hu : ∀ i : I, ∃ Y : N, UniversalName (ordLabel (entry i).ord) Y) (l : Levels ρ) :
    OneValency P l k hr.aleph0_le := by
  obtain ⟨W,H,univ⟩ := first_universal hr he hi hk hs mt hu l
  let K (i : I) := Classical.choice (local_book he hi mt H i)
  have lift := ListBook.lift_universal K (self_le_add_left _ _) hi
    ((tail_size he).trans hi.le) hr hk univ
  obtain ⟨⟨Y,hY,all⟩,one⟩ := lift_one hr lift
  obtain ⟨localN,globalN⟩ := lift_matrix_numbers hr lift
  have recvr : ValReceiver l Y := ⟨hY,all⟩
  exact ⟨⟨Y,recvr,recvr.filtered hr ((self_le_add_left _ _).trans hi.le) hk hs,
    recvr.assigned hr he hi hk mt⟩,one,localN,globalN ne⟩

variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {s : Set (Index κ)}

/-- The bounded arm, with all data on one successor tail. -/
def BoundedValencies (A : GroundScale κ 0) (s : Set (Index κ)) (P : Type u) [Preorder P] : Prop :=
  ∀ ρ : Cardinal.{u}, ∀ hr : ρ.IsSingular, ℵ_ ρ.ord ≠ ρ → ¬BadCofinal A s ρ →
    ∃ α : Ordinal.{u}, ℵ_ α = ρ ∧ α.card + ℵ₀ < ρ ∧
    ∃ k < ρ, α.card + ℵ₀ < k ∧ (∃ a, k = succ a) ∧
      MenuTail P ρ (α.card + ℵ₀) k ∧ PoolCover P PUnit.{u+1} ρ (α.card + ℵ₀) k ⊤ ∧
      (∀ c : PosetRO P, c ≠ ⊥ → poolNumber ρ (α.card + ℵ₀) c = 1) ∧
      ∀ l : Levels ρ, OneValency P l k hr.aleph0_le

theorem ProductConclusions.bounded_valency {d : ∀ i, Factor (A.ν i)}
    (pc : ProductConclusions A s d) (tf : TailFunctions (ProductOrder d))
    (hκ : κ.IsSingular) (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a) :
    BoundedValencies A s (ProductOrder d) := by
  intro ρ hr hn no
  obtain ⟨α,he,hθ⟩ := nonfixed_index hr hn
  have hp : RegularProtection (ProductOrder d) := by
    intro _ _ hψ hlt
    exact product_protects (A := A) hκ gch d hψ hlt
  obtain ⟨k,hk,hi,hs,mt,hu⟩ := late_receivers pc.ordinary hr no he hθ tf hp
  exact ⟨α,he,hθ,k,hk,hi,hs,mt,singleton_pools mt.banks ⊤,
    fun _ hc => pool_number hi hk mt.banks hc,
    single_receiver hr pc.inhabited he hi hk hs mt hu⟩

#print OneValency
#check single_receiver
#print BoundedValencies
#print axioms single_receiver
#print axioms ProductConclusions.bounded_valency
end MixedBV
end
