import MBV.FilSize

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
variable {W : Type u} {θ : Cardinal.{u}} {H : FirstHost P ρ k W}
open scoped Classical
namespace ListBook
local notation "S" => DeltaCount.Stage
local notation "U" => Copies ρ k W
variable (K : ∀ i : CardTail ρ k true, ListBook H θ i)

def keep (v : U) : B := upperDegree ((raw K).bit v) (S (H.val v.2.1))

/-- Isolate a copy on the pieces where its ambient star is too large.
The test is applied to the untrimmed graph. -/
def trimmed : BooleanSimpleGraph B U where
  bit v w := keep K v ⊓ keep K w ⊓ (raw K).bit v w
  symm v w := by rw [inf_comm (keep K v),(raw K).symm]
  loopless v := by rw [(raw K).loopless,inf_bot_eq]

theorem trimmed_bound (v : U) :
    upperDegree ((trimmed K).bit v) (S (H.val v.2.1)) = ⊤ := by
  let t := ports ((raw K).bit v) (S (H.val v.2.1))
  have cov (w : U) : ⊤ ⊓ (trimmed K).bit v w ≤ ⨆ i, t.atSlot i w := by
    rw [t.exactList]
    exact inf_le_right.trans (inf_le_inf inf_le_left le_rfl)
  exact top_unique (le_iSup
    (fun a : LocalList ((trimmed K).bit v) (S (H.val v.2.1)) => a.piece)
    ⟨⊤,t.atSlot,t.single,cov⟩)

def liftHost (hi : ℵ₀ ≤ ρ) (hk : k ≤ ρ) : Lifted P ρ U where
  graph := trimmed K
  val v := H.val v.2.1
  below v := deg_lt hi (H.deg v.2.1)
  small := roster_size hi hk H
  bound := trimmed_bound K

#print axioms trimmed_bound
#print axioms liftHost
end ListBook
end MixedBV
end
