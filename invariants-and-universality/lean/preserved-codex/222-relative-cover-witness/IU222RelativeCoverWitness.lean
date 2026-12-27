import IU222ActualRelativeOpen
import IU222ActualRelativeCompact

/-! Transfer a particular marked open cover of a compact observation
cell, not merely the infimum of its covering costs. Both banks live in
one actual relative model, and each cover statement uses its own reals. -/
open IU16410 IU823FO IU821FO Classical
open IU222FO.DigitPredictor IU222FO.SharedNatGraph

noncomputable section
namespace IU222FO.RelativeCover
universe u
variable {M I O : Model.{u}}

set_option maxHeartbeats 15000000
set_option maxRecDepth 7300

def CompactOpenCover (W E : Real M) (j k : N M) : Prop :=
  ∀ x, ¬OpenAt W j x → OpenAt E k x

def CoverWitness (W E : Real M) (j k : N M) : Prop :=
  Bound E k ∧ CompactOpenCover W E j k

/-- Use one open row for the union of both supplied open rows. -/
theorem combined_row (W E : Real M) (j k : N M) :
    ∃ U : Real M, ∀ w, Mark U 0 w ↔ Mark W j w ∨ Mark E k w := by
  let w := (Num.norm (V.root M)).hi
  obtain ⟨U,hU⟩ := mark_set (fun _ w => Mark W j w ∨ Mark E k w)
    ((markD (RV.const W) (Num.const j) w).or (markD (RV.const E) (Num.const k) w))
  exact ⟨U,hU 0⟩

theorem combined_open {W E U : Real M} {j k : N M}
    (Umark : ∀ w, Mark U 0 w ↔ Mark W j w ∨ Mark E k w) (x : Real M) :
    OpenAt U 0 x ↔ OpenAt W j x ∨ OpenAt E k x := by
  constructor
  · rintro ⟨w,mark,c⟩
    exact ((Umark _).mp mark).imp (fun h => ⟨_,h,c⟩) (fun h => ⟨_,h,c⟩)
  · rintro (⟨w,h,c⟩ | ⟨w,h,c⟩)
    · exact ⟨_,(Umark _).mpr (.inl h),c⟩
    · exact ⟨_,(Umark _).mpr (.inr h),c⟩

private theorem empty_cylinder (x : Real M) : InCyl x 0 := by
  intro d h
  rw [lo_zero] at h
  exact (lt0 _ h).elim

theorem cover_iff_no_closed_root {W E U : Real M} {j k : N M}
    (Umark : ∀ w, Mark U 0 w ↔ Mark W j w ∨ Mark E k w) :
    CompactOpenCover W E j k ↔ ¬ ClosedHit U 0 0 := by
  constructor
  · rintro c ⟨x,_,hx⟩
    have n : ¬ OpenAt W j x := fun h => hx ((combined_open Umark x).mpr (.inl h))
    exact hx ((combined_open Umark x).mpr (.inr (c x n)))
  · intro h x hx
    apply Classical.byContradiction
    intro n
    exact h ⟨x,empty_cylinder x,fun v => ((combined_open Umark x).mp v).elim hx n⟩

/-- No transfer of arbitrary existential statements is assumed. Failure
is a hit of one literal closed bank at the empty cylinder, whose common
word test has already been checked. -/
theorem cover_between (e : Embed I O) (W E : Real I) (j k : N I) :
    CompactOpenCover (e.real W) (e.real E) (e.nat j) (e.nat k) ↔
      CompactOpenCover W E j k := by
  obtain ⟨U,hU⟩ := combined_row W E j k
  have hU' (w : N O) : Mark (e.real U) 0 w ↔
      Mark (e.real W) (e.nat j) w ∨ Mark (e.real E) (e.nat k) w := by
    obtain ⟨w,rfl⟩ := e.nat_onto w
    rw [← e.nat_zero,e.mark_iff,e.mark_iff,e.mark_iff]
    exact hU w
  have h := e.closedHit_iff U 0 0
  rw [e.nat_zero] at h
  rw [cover_iff_no_closed_root hU',cover_iff_no_closed_root hU,h]

theorem witness_between (e : Embed I O) (W E : Real I) (j k : N I) :
    CoverWitness (e.real W) (e.real E) (e.nat j) (e.nat k) ↔ CoverWitness W E j k :=
  and_congr (SharedOpenCut.bound_iff_between e E k) (cover_between e W E j k)

/-- Consume the transported *particular* cover through the original
compact finite-subcover and thin-prefix statements. -/
theorem witness_materializes {W E : Real M} {j k : N M} (h : CoverWitness W E j k) :
    Thin (fun x => ¬ OpenAt W j x) k ∧
      ∃ n, stretch (size (fun x => ¬ OpenAt W j x) n) k ≤ pow n ∧
        ∀ x, ¬ OpenAt W j x → stage E k n x := by
  have thin : Thin (fun x => ¬ OpenAt W j x) k := ⟨E,h.1,h.2⟩
  obtain ⟨n,f⟩ := compact_open_cover_at_level W E j k h.2
  have v := size_mono (fun r => (openR W j r).neg) (stageR E k n) n f
  have b := (bound_iff E k).mp h.1 n
  exact ⟨thin,n,ll (stretch_mono k v) b,f⟩

/-- Recover each native bank from one real joint parameter. -/
def bankLeft (B : Real M) : Real M := tape (fun t => bit B (ev t))
def bankRight (B : Real M) : Real M := tape (fun t => bit B (S (ev t)))

private theorem left_bit (B : Real M) (i : N M) :
    bit (bankLeft B) i = bit B (ev i) := by
  let i' := Num.norm (V.root M)
  have q : Inside (fun t => bit B (ev t)) := graph_exists (bitD (RV.const B) (i'.add i'))
  exact (q.bit_tape i).trans (bit_bool _ _)

private theorem right_bit (B : Real M) (i : N M) :
    bit (bankRight B) i = bit B (S (ev i)) := by
  let i' := Num.norm (V.root M)
  have q : Inside (fun t => bit B (S (ev t))) := graph_exists (bitD (RV.const B) (i'.add i').s)
  exact (q.bit_tape i).trans (bit_bool _ _)

theorem bank_left_join (W E : Real M) : bankLeft (join W E) = W :=
  Real.by_bit fun i => (left_bit (join W E) i).trans ((join_spec W E i).1)

theorem bank_right_join (W E : Real M) : bankRight (join W E) = E :=
  Real.by_bit fun i => (right_bit (join W E) i).trans ((join_spec W E i).2)

theorem bank_left_lift (e : Embed I O) (B : Real I) :
    e.real (bankLeft B) = bankLeft (e.real B) := by
  apply Real.by_bit
  intro i
  obtain ⟨i,rfl⟩ := e.nat_onto i
  rw [← e.real_bit,left_bit,left_bit,e.real_bit]
  congr 1
  exact e.nat_plus i i

theorem bank_right_lift (e : Embed I O) (B : Real I) :
    e.real (bankRight B) = bankRight (e.real B) := by
  apply Real.by_bit
  intro i
  obtain ⟨i,rfl⟩ := e.nat_onto i
  rw [← e.real_bit,right_bit,right_bit,e.real_bit,e.nat_succ]
  congr 2
  exact e.nat_plus i i

/-- Both actual ordinary banks reside in L of a single real, and the
same chosen open cover witnesses compact thinness on either side. -/
theorem one_parameter_witness (W E : Real M) :
    let p := join W E
    let e := ActualRelative.compare p
    ∃ W₀ E₀ : Real (ActualRelative.inner p),
      e.real W₀ = W ∧ e.real E₀ = E ∧
      ∀ j k, CoverWitness W E (e.nat j) (e.nat k) ↔ CoverWitness W₀ E₀ j k := by
  let p := join W E
  let e := ActualRelative.compare p
  let r := ActualRelative.innerReal p
  have lw : e.real (bankLeft r) = W := by
    rw [bank_left_lift,show e.real r = p from ActualRelative.compare_parameter p,show p = join W E from rfl,bank_left_join]
  have le : e.real (bankRight r) = E := by
    rw [bank_right_lift,show e.real r = p from ActualRelative.compare_parameter p,show p = join W E from rfl,bank_right_join]
  refine ⟨bankLeft r,bankRight r,lw,le,fun j k => ?_⟩
  simpa only [lw,le] using witness_between e (bankLeft r) (bankRight r) j k

/-- Direct consumer for the prefix-index row of the compact observation
bank: the unchanged compact prefix receiver works with the very same
cover row, with no unproved cross-model observation formula. -/
theorem observation_prefix_witness (W E : Real M) :
    let p := join W E
    let e := ActualRelative.compare p
    ∃ W₀ E₀ : Real (ActualRelative.inner p),
      e.real W₀ = W ∧ e.real E₀ = E ∧
      ∀ j m k, CoverWitness W E (cp (e.nat j) (e.nat m)) (e.nat k) →
        Thin (fun x => ¬ OpenAt W₀ (cp j m) x) k ∧
        ∃ n, stretch (size (fun x => ¬ OpenAt W₀ (cp j m) x) n) k ≤ pow n ∧
          ∀ x, ¬ OpenAt W₀ (cp j m) x → stage E₀ k n x := by
  let p := join W E
  let e := ActualRelative.compare p
  obtain ⟨A,B,a,b,h⟩ := one_parameter_witness W E
  refine ⟨A,B,a,b,fun j m k c => witness_materializes ((h (cp j m) k).mp ?_)⟩
  change CoverWitness W E (e.nat (cp j m)) (e.nat k)
  rw [e.nat_cp]
  exact c

end IU222FO.RelativeCover
