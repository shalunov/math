import IU1637NamedFamily
import IU1637NamedRun

/-! Exact coverage, for the original named set of hosts. Its enumeration
may have repetitions and is required only on the ambient Boolean piece.
No single representative is selected in a Boolean existential. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1637.Normal
open Cardinal EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632
variable {P : Type u} [Preorder P] {lam κ μ ν : Cardinal.{u}} {b : PosetRO P}
  {M L T J A A' : Name (PosetRO P)}

def hit (lam κ : Cardinal.{u}) (M A : Name (PosetRO P)) : PosetRO P :=
  ⨆ H, mem H M ⊓ represented lam κ A H

def namedCovers (lam κ μ : Cardinal.{u}) (M : Name (PosetRO P)) : PosetRO P :=
  family κ μ M ⊓ ⨅ A, valid lam A ⇨ hit lam κ M A

def tables (κ μ : Cardinal.{u}) (L : Name (PosetRO P)) : Carrier μ → Table P κ :=
  fun i => matrix κ (Raw.read L i)

def coversOn (lam : Cardinal.{u}) (b : PosetRO P) (H : Carrier μ → Table P κ) : Prop :=
  ∀ A : Table P lam, b ≤ ⨆ i, ⨆ D, ⨆ E, matchesTable A (H i) D E

/-- Each refinement sees the same witnesses in the set and its graph. -/
theorem index_hit (h : Indexing μ b M L) (A : Name (PosetRO P)) :
    b ⊓ hit lam κ M A = b ⊓ ⨆ i : Carrier μ, represented lam κ A (Raw.read L i) := by
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · unfold hit
    rw [inf_iSup_eq]
    refine iSup_le fun H => ?_
    rw [← inf_assoc]
    refine (inf_le_inf_right _ (h.full H)).trans ?_
    rw [iSup_inf_eq]
    exact iSup_le fun i => le_iSup_of_le i (represented_congr inf_le_left inf_le_right)
  · rw [inf_iSup_eq]
    exact iSup_le fun i => le_iSup_of_le (Raw.read L i)
      (le_inf (inf_le_left.trans (h.member i)) inf_le_right)

theorem index_matches (hκ : ℵ₀ ≤ κ) (h : Indexing μ b M L) (A : Name (PosetRO P)) :
    b ⊓ hit lam κ M A =
      b ⊓ ⨆ i, ⨆ D, ⨆ E, matchesTable (matrix lam A) (tables κ μ L i) D E := by
  rw [index_hit h]
  simp only [represented_eq hκ, tables]

/-- All guest names, including those that are valid only on a smaller piece. -/
theorem named_iff_on (hκ : ℵ₀ ≤ κ) (hf : b ≤ family κ μ M) (h : Indexing μ b M L) :
    b ≤ namedCovers lam κ μ M ↔ coversOn lam b (tables κ μ L) := by
  constructor
  · intro hc B
    obtain ⟨X,hX,he⟩ := matrix_code B
    have hx := le_himp_iff.mp ((hc.trans inf_le_right).trans (iInf_le _ X))
    rw [hX, inf_top_eq] at hx
    have hy := (le_inf le_rfl hx).trans_eq (index_matches hκ h X)
    rw [he] at hy
    exact hy.trans inf_le_right
  · intro hc
    refine le_inf hf (le_iInf fun A => le_himp_iff.mpr (inf_le_left.trans ?_))
    exact ((le_inf le_rfl (hc (matrix lam A))).trans_eq
      (index_matches hκ h A).symm).trans inf_le_right

/-- Conditional equivalence to the unchanged §16.3.7 predicate. -/
theorem named_iff_covers {p : P} (hκ : ℵ₀ ≤ κ) (hf : condition p ≤ family κ μ M)
    (h : Indexing μ (condition p) M L) :
    condition p ≤ namedCovers lam κ μ M ↔ Covers lam p (tables κ μ L) :=
  named_iff_on hκ hf h

/-- Binary specialization of the family-to-list passage. A single graph
enumerating this very family is obtained on the original condition. -/
theorem binary_family_to_list (hκ : ℵ₀ ≤ κ) (hp : ⊥ < b) :
    b ≤ namedCovers lam κ μ M ↔ b ≤ family κ μ M ∧
      ∃ L, Indexing μ b M L ∧ coversOn lam b (tables κ μ L) := by
  constructor
  · intro hc
    have hf := hc.trans inf_le_left
    obtain ⟨L,hL,_⟩ := family_index hp hf
    exact ⟨hf,L,hL,(named_iff_on hκ hf hL).mp hc⟩
  · rintro ⟨hf,L,hL,hc⟩
    exact (named_iff_on hκ hf hL).mpr hc

/-- Conversely any covering list gives a genuine small covering set.
The zero size case is excluded by coverage itself. -/
theorem binary_list_to_family (hκ : ℵ₀ ≤ κ) (hp : ⊥ < b)
    {H : Carrier μ → Table P κ} (hc : coversOn lam b H) :
    ∃ M L : Name (PosetRO P), b ≤ namedCovers lam κ μ M ∧ Indexing μ b M L ∧
      tables κ μ L = H := by
  obtain ⟨j,_⟩ := positivePiece hp (hc (fun _ _ => ⊥))
  obtain ⟨M,L,hf,hi,he⟩ := matrix_family H j
  have e : tables κ μ L = H := funext he
  exact ⟨M,L,(named_iff_on hκ (le_top.trans hf.ge) (hi.mono le_top)).mpr
    (by rw [e]; exact hc),hi.mono le_top,e⟩

theorem exists_named_iff {p : P} (hκ : ℵ₀ ≤ κ) :
    (∃ M : Name (PosetRO P), condition p ≤ namedCovers lam κ μ M) ↔
      ∃ H : Carrier μ → Table P κ, Covers lam p H := by
  have hp : ⊥ < condition p := bot_lt_iff_ne_bot.mpr (condition_nonzero p)
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨_,L,_,hc⟩ := (binary_family_to_list hκ hp).mp hM
    exact ⟨tables κ μ L,hc⟩
  · rintro ⟨H,hH⟩
    obtain ⟨M,_,hM,_⟩ := binary_list_to_family (H := H) (lam := lam) hκ hp hH
    exact ⟨M,hM⟩

end IU1637.Normal
