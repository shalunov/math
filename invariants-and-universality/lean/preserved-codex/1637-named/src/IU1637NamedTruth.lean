import IU1637NamedGuests
import IU1637SystemList

/-! Boolean existence of a small binary cover. The κ-valued square
comparison uses the public system theorem separately, keeping binary
coverage free of any κ-colour premise. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1637.Normal
open Cardinal EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632
variable {P : Type u} [Preorder P] {lam κ μ : Cardinal.{u}}

/-- The size test without any nonemptiness conjunct. -/
def boundedCover (lam κ μ : Cardinal.{u}) (M : Name (PosetRO P)) : PosetRO P :=
  ((⨆ G : Name (PosetRO P),
    SetFormula.bankFunctionTruth M (check (ordPreset μ.ord)) G ⊓
    SetFormula.bankCoverageTruth M (check (ordPreset μ.ord)) G) ⊓
    (⨅ H, mem H M ⇨ valid κ H)) ⊓
  ⨅ A, valid lam A ⇨ hit lam κ M A

/-- The empty guest relation already forces a member. Consequently using
Raw.smallValue imposes no extra condition on a covering family. -/
theorem bounded_eq (M : Name (PosetRO P)) :
    boundedCover lam κ μ M = namedCovers lam κ μ M := by
  apply le_antisymm
  · let b := boundedCover lam κ μ M
    obtain ⟨A,hv,_⟩ := matrix_code (fun _ _ => ⊥ : Table P lam)
    have h : b ≤ ⨅ X, valid lam X ⇨ hit lam κ M X := inf_le_right
    have hA := le_himp_iff.mp (h.trans (iInf_le _ A))
    rw [hv,inf_top_eq] at hA
    have hne : b ≤ ⨆ X, mem X M := hA.trans (iSup_mono fun _ => inf_le_left)
    exact le_inf (le_inf (le_inf hne (inf_le_left.trans inf_le_left))
      (inf_le_left.trans inf_le_right)) inf_le_right
  · exact le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)) inf_le_right

def familyTruth (P : Type u) [Preorder P] (lam κ μ : Cardinal.{u}) : PosetRO P :=
  ⨆ M : Name (PosetRO P), namedCovers lam κ μ M

def matrixTruth (P : Type u) [Preorder P] (lam κ μ : Cardinal.{u}) : PosetRO P :=
  ⨆ H : Carrier μ → Table P κ, ⨅ A : Table P lam,
    ⨆ m, ⨆ F, ⨆ G, matchesTable A (H m) F G

theorem family_eq_matrix (hκ : ℵ₀ ≤ κ) :
    familyTruth P lam κ μ = matrixTruth P lam κ μ := by
  refine le_antisymm (iSup_le fun M => ?_) (iSup_le fun H => ?_)
  · rcases bot_le.eq_or_lt (b := namedCovers lam κ μ M) with h|h
    · exact h.ge.trans bot_le
    obtain ⟨_,L,_,hc⟩ := (binary_family_to_list hκ h).mp le_rfl
    exact le_iSup_of_le (tables κ μ L) (le_iInf hc)
  · let b := ⨅ A : Table P lam, ⨆ m, ⨆ F, ⨆ G, matchesTable A (H m) F G
    rcases (show ⊥ ≤ b from bot_le).eq_or_lt with h|h
    · exact h.ge.trans bot_le
    obtain ⟨M,_,hm,_⟩ := binary_list_to_family (lam := lam) (H := H) hκ h
      (fun A => iInf_le _ A)
    exact le_iSup_of_le M hm

/-- Original §16.3.1 κ-colour system families on the same carrier
give actual binary relation families of the same size bound. -/
theorem system_to_named {p : P} {M : Name (PosetRO P)} (hκ : ℵ₀ ≤ κ)
    (hm : condition p ≤ (square lam).familyCovers κ μ M) :
    ∃ q ≤ p, ∃ N : Name (PosetRO P), condition q ≤ namedCovers lam κ μ N := by
  obtain ⟨q,hq,H,hH⟩ := system_list_covers hκ hm
  exact ⟨q,hq,(exists_named_iff hκ).mpr ⟨H,hH⟩⟩

end IU1637.Normal
