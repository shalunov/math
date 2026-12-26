import IU1636FinalPowers
import IU1636Square
import IU1636FullClosed
import IU1636Cardinal
import UniformArrayPackingExact

/-! The countable part of §15.5.2 at the actual named interface. The
label for the row is a single mixed ordinal, obtained by short decision.
Decisions along the whole sequence are simultaneous. -/
noncomputable section
namespace IU.Model1636
open Cardinal Order EastonGround DeltaCount IU1632
open IU1633.Names
open IU.Root.Packing

variable {P : Type} [Preorder P] {A K : Type}
local notation "B" => PosetRO P

theorem short_choice [Nonempty K] (hc : SparseSpectrum.ClosedBelow (ℵ_ 1) P)
    (f : ℕ → Index B K) : ∃ u : Index B (ℕ → K), ∀ s n, u.piece s ≤ (f n).piece (s n) := by
  have h : (⨆ s : ℕ → K, ⨅ n, (f n).piece (s n)) = ⊤ := by
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup _ _).mpr
    intro q _
    obtain ⟨r,hr,s,hs⟩ := ro_decide_short _ hc
      (show #ℕ < (ℵ_ 1 : Cardinal.{0}) by rw [mk_nat]; exact aleph0_lt_aleph_one)
      (fun n => (f n).piece) q (fun n => by rw [(f n).total]; exact le_top)
    exact ⟨r,hr,s,(condition_le_iff _ _).mp (le_iInf hs)⟩
  obtain ⟨u,hu⟩ := Index.select (fun s : ℕ → K => ⨅ n, (f n).piece (s n)) h.ge
  exact ⟨u,fun s n => (top_inf_eq _).ge.trans ((hu s).trans (iInf_le _ n))⟩

def bitTruth {D : Type} [CompleteBooleanAlgebra D] (b : Bool) : D :=
  if b then ⊤ else ⊥

theorem bits_at {f g : ℕ → B} {p : B} :
    p ≤ finalSameBits f g ↔ ∀ n, p ⊓ f n = p ⊓ g n := by
  constructor
  · intro h n
    have hx := h.trans (iInf_le _ n)
    exact le_antisymm (le_inf inf_le_left (le_himp_iff.mp (hx.trans inf_le_left)))
      (le_inf inf_le_left (le_himp_iff.mp (hx.trans inf_le_right)))
  · intro h
    exact le_iInf fun n => le_inf (le_himp_iff.mpr ((h n).le.trans inf_le_right))
      (le_himp_iff.mpr ((h n).ge.trans inf_le_right))

theorem decode_weights [Nonempty A] (code : A ↪ (ℕ → Bool)) (z : ℕ → B) :
    ∃ c : Index B A, ∀ a (p : B),
      (∀ n, p ⊓ z n = p ⊓ bitTruth (code a n)) → p ≤ c.piece a := by
  let w (a : A) := finalSameBits z (fun n => bitTruth (code a n))
  have hdis (a b : A) (h : a ≠ b) : Disjoint (w a) (w b) := by
    have hn := code.injective.ne h
    obtain ⟨n,hn⟩ := Function.ne_iff.mp hn
    have he := (bits_at.mp (inf_le_left : w a ⊓ w b ≤ w a) n).symm.trans
      (bits_at.mp (inf_le_right : w a ⊓ w b ≤ w b) n)
    apply disjoint_iff_inf_le.mpr
    cases ha : code a n <;> cases hb : code b n <;>
      simp only [ha,hb,bitTruth,Bool.false_eq_true,ite_false,ite_true,
        inf_bot_eq,inf_top_eq] at he hn <;> first | contradiction | exact he.le | exact he.ge
  obtain ⟨F,hF,hA,hW⟩ := totalize_partial (Classical.arbitrary A) w hdis
  exact ⟨⟨F,hF,fun _ _ h => hA _ _ h⟩, fun a _ h => (bits_at.mpr h).trans (hW a)⟩

/-- A row label reads all the bits from a single simultaneous decision. -/
theorem pack_label [Nonempty K] (hc : SparseSpectrum.ClosedBelow (ℵ_ 1) P)
    (e : (ℕ → K) ↪ K) (s : ℕ → Index B K) :
    ∃ u : Index B K, ∀ i n, u.piece i ≤ (s n).piece (Function.invFun e i n) := by
  obtain ⟨a,ha⟩ := short_choice hc s
  have h : ⊤ ≤ ⨆ i, a.piece (Function.invFun e i) := by
    rw [← a.total]
    refine iSup_le fun z => le_iSup_of_le (e z) ?_
    rw [Function.leftInverse_invFun e.injective z]
  obtain ⟨u,hu⟩ := Index.select _ h
  exact ⟨u, fun i n => (top_inf_eq _).ge.trans ((hu i).trans (ha _ n))⟩

/-- Countable packing of arbitrary names, with independent row and column maps. -/
theorem names_countable [Nonempty K] [Nonempty A]
    (hc : SparseSpectrum.ClosedBelow (ℵ_ 1) P)
    (axis : (K × ℕ) ↪ K) (seq : (ℕ → K) ↪ K) (code : A ↪ (ℕ → Bool))
    (hb : BitSquare P K) : ColorSquare P K A := by
  obtain ⟨H,hH⟩ := hb
  choose F hF using fun i j => decode_weights code (fun n => H (Function.invFun seq i n) j)
  refine ⟨F, fun t => ?_⟩
  let r (a : A) (n : ℕ) : B := bitTruth (code a n)
  let T (x y : K) := paste r (t x y)
  obtain ⟨u,v,hu⟩ := hH (fun i y => T (Function.invFun axis i).1 y (Function.invFun axis i).2)
  choose w hw using fun x => pack_label hc seq (fun n => u (axis (x,n)))
  refine ⟨w,v,fun x y i j a => hF i j a _ fun n => ?_⟩
  have h := hu (axis (x,n)) y (Function.invFun seq i n) j
  rw [Function.leftInverse_invFun axis.injective (x,n)] at h
  have cut {p q x y : B} (he : p ⊓ x = p ⊓ y) (hle : q ≤ p) : q ⊓ x = q ⊓ y := by
    simpa only [← inf_assoc,inf_eq_left.mpr hle] using congrArg (fun b => q ⊓ b) he
  exact (cut h (inf_le_left.trans (inf_le_inf_right _ (hw x i n)))).trans
    (paste_at r (t x y) a inf_le_right n)

open IU.Root.Ch17.JointGroups

theorem countable_palette (ch : Cardinal.continuum.{0} = ℵ_ 1)
    (hc : SparseSpectrum.ClosedBelow (ℵ_ 1) P)
    (hb : BitSquare P (Stage (succ (ℵ_ 1 : Cardinal.{0})))) :
    ColorSquare P (Stage (succ (ℵ_ 1 : Cardinal.{0}))) (Stage (ℵ_ 1 : Cardinal.{0})) := by
  let κ : Cardinal.{0} := succ (ℵ_ 1)
  have hκ : ℵ₀ ≤ κ := (aleph0_le_aleph _).trans (Order.le_succ _)
  have hν : ℵ₀ ≤ (ℵ_ 1 : Cardinal.{0}) := aleph0_le_aleph _
  let : Nonempty (Stage κ) := ⟨zeroSlot hκ⟩
  let : Nonempty (Stage (ℵ_ 1 : Cardinal.{0})) := ⟨zeroSlot hν⟩
  have hs : #(ℕ → Slot κ) ≤ κ := by
    rw [mk_arrow,lift_id,lift_id,mk_nat,mk_ord_toType]
    rw [show κ = ℵ_ 2 from (succ_aleph 1).trans (congrArg aleph one_add_one_eq_two)]
    exact (countable_power_of_ch ch).le
  have he : #(Slot (ℵ_ 1 : Cardinal.{0})) ≤ #(ℕ → Bool) := by
    rw [mk_arrow,lift_id,lift_id,mk_nat,mk_bool,mk_ord_toType]
    exact Cardinal.aleph_one_le_continuum
  let axis : (Slot κ × ℕ) ↪ Slot κ :=
    toOrdinalSlots (slot_card_pair hκ (mk_ord_toType _).le (mk_nat.trans_le hκ))
  exact names_countable hc axis (toOrdinalSlots hs) ((le_def _ _).mp he).some hb

#print axioms names_countable
#print axioms countable_palette
end IU.Model1636
