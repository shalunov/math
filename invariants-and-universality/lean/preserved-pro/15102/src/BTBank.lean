import BTComparable
import BTSheet
import Mathlib.SetTheory.Cardinal.Finsupp

/-! A single Boolean-array cover yields a family of sets of presentations.
Within each set, all entries on common blocks agree. -/
namespace Blocks
universe u
open Cardinal IU.Root.Packing
variable {k D : Type u} [Field k] {μ δ a b : Cardinal.{u}}

theorem slot_space_card (ha : ℵ₀ ≤ a) (hk : #k ≤ a) : #(Slot a →₀ k) ≤ a := by
  have : Infinite (Slot a) := infinite_iff.mpr (ha.trans_eq (mk_ord_toType a).symm)
  rw [mk_finsupp_of_infinite,mk_ord_toType]
  exact max_le le_rfl hk

theorem Sheet.values_card (n : ℕ) (hμ : ℵ₀ ≤ μ) (hmd : μ ≤ δ)
    (hD : #D ≤ 2^δ) : #(Sheet.Values n (Slot μ) D) ≤ 2^δ := by
  have hd := hμ.trans hmd
  have h := hd.trans (cantor δ).le
  have hp : #((Fin (n+1) → Slot μ) → D × D) ≤ 2^δ := by
    rw [mk_arrow,lift_id,lift_id]
    calc
      _ ≤ (2^δ) ^ #(Fin (n+1) → Slot μ) :=
        power_le_power_right (slot_card_pair h hD hD)
      _ ≤ (2^δ) ^ δ := power_le_power_left (aleph0_pos.trans_le h).ne'
        ((slot_card_power hμ _).trans hmd)
      _ = 2^δ := by rw [← power_mul, mul_eq_self hd]
  rw [Sheet.Values,mk_arrow,lift_uzero,mk_fin,lift_natCast]
  exact (power_le_power_right hp).trans (power_nat_le h)

theorem sheet_bank {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
    (hμ : ℵ₀ ≤ μ) (hmd : μ ≤ δ) (hda : δ ≤ a) (ha : a ≤ 2^δ)
    (hab : a ≤ b) (hpow : b^δ = b) (hk : #k ≤ a) :
    ∃ (J : Type u) (S : J → Set (Sheet k (Slot a →₀ k) (Slot b) (Slot μ))),
      #J ≤ ArrayNumber (n+1) a b Bitslot.{u} ∧
      (∀ j, (∀ i : S j, i.val.Good lie T n) ∧ Comparable (S j) n) ∧
      ∀ G : Algebra k, #G.V ≤ a → Member lie T n μ G.op →
        ∃ j, ∃ i : S j, Embeds G i.val.alg := by
  have hma := hmd.trans hda
  have hai := hμ.trans hma
  have hX := Sheet.values_card n hμ hmd ((slot_space_card hai hk).trans ha)
  obtain ⟨C,hC,cover⟩ := common_cover (n := n) hai hab hda hpow hX
  let S := fun j : C => Sheet.readers lie T n j.val
  refine ⟨C,S,hC,fun j => ⟨fun i => i.property.1,Sheet.readers_comparable lie T n j.val⟩,?_⟩
  intro G hg hm
  obtain ⟨P,hp,emb⟩ := realize_sheet hm hg hμ hma
  obtain ⟨H,hH,e,read⟩ := cover (P.encode n)
  obtain ⟨R,hr,alg,reg,entry⟩ := reindex_sheet P hp e
  refine ⟨⟨H,hH⟩,⟨R,Sheet.reindex_reads P R e H hr reg entry read⟩,?_⟩
  change Embeds G R.alg
  rw [alg]
  exact emb

end Blocks
