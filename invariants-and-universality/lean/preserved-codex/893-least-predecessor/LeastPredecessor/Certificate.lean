import LeastPredecessor.UpperTest
open Set MeasureTheory Encodable
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder rawCylinder_closed)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace LeastPredecessor.Upper
noncomputable section
local notation "R" => ActualTotalRecursiveIn
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {O : Set (ℕ →. ℕ)} {A B G V S x y z : Tape} {c d e : Expr}
  {a b f g l m n i v w t h : ℕ → ℕ}

/-- A forward bit that has not yet converged is unrestricted. -/
def fits (d : Expr) (x : Tape) (t h : ℕ) (y : Tape) :=
  ∀ i < h, ∀ b < 2, out d x t i b → b = tapeNat y i

theorem fits_r (d : Expr) {X Y : ℕ → Tape} (hx : Digits O X) (ht : R O t)
    (hh : R O h) (hy : Digits O Y) :
    Check O (fun j => fits d (X j) (t j) (h j) (Y j)) := by
  unfold fits
  apply Check.all hh
  apply Check.all (.const 2)
  exact (out_r d (hx.sub (projL .left)) (ht.comp (projL .left)) (projR .left) .right).imp
    (Check.eq .right (hy _ _ (projL .left) (projR .left)))

variable {k h t b i j q l : ℕ} {r : Tape}

theorem computes.fits (hd : computes d x y) (t h : ℕ) : fits d x t h y :=
  fun i _ _ _ u => evaluates_unique u.eval (hd i)

theorem fits.change (hf : fits d x t h y) (he : Agree h y z) :
    fits d x t h z := fun i hi b hb hu =>
  (hf i hi b hb hu).trans (congrArg Bool.toNat (he i hi))

theorem fits.restrict (hf : fits d x t h y) (he : Agree t x z) :
    fits d z t h y := fun i hi b hb hu => hf i hi b hb (hu.localize he.symm)

theorem fits.weaken (hf : fits d x t h y) (le : k ≤ t) :
    fits d x k h y := fun i hi b hb hu => hf i hi b hb (hu.grow le)

theorem fits.forced (hf : fits d x t h y) (hw : writes d x t h z) : Agree h z y := by
  intro i hi
  apply bool_digit
  exact hf i hi _ (by cases z i <;> decide) (hw i hi)

/-- Bounded simulation on every branch compatible with the forward records.
    The price inside paid ranges over *all* alternative tapes. -/
def cert (c d e : Expr) (A x : Tape) (l q t : ℕ) :=
  ∀ v < 2^(deadline q), ∀ s < 2^(deadline q),
    fits d x t (deadline q) v.testBit → fits e x t (deadline q) s.testBit →
    paid c (join (A,v.testBit)) l q s.testBit

theorem cert_r (c d e : Expr) {X Y : ℕ → Tape} {l t : ℕ → ℕ}
    (ha : Digits O X) (hx : Digits O Y) (hl : R O l) (hq : R O a) (ht : R O t) :
    Check O (fun j => cert c d e (X j) (Y j) (l j) (a j) (t j)) := by
  have hd : R O (fun j => deadline (a j)) := projL (projR (projR hq))
  unfold cert
  apply Check.all (twoPow hd)
  apply Check.all (twoPow (hd.comp .left))
  apply Check.imp (fits_r d (hx.sub (projL .left)) (ht.comp (projL .left))
    (hd.comp (projL .left)) (Digits.mask (projR .left)))
  apply Check.imp (fits_r e (hx.sub (projL .left)) (ht.comp (projL .left))
    (hd.comp (projL .left)) (Digits.mask .right))
  exact paid_r c ((ha.sub (projL .left)).weave (Digits.mask (projR .left)))
    (hl.comp (projL .left)) (hq.comp (projL .left)) (Digits.mask .right)

theorem paid.change (hp : paid c B l q S) (hx : Agree (deadline q) B x)
    (hy : Agree (deadline q) S y) : paid c x l q y :=
  ⟨(cheap_congr c hx (Agree.refl _ _)).mp hp.1, hp.2.localize (hx.weave hy)⟩

theorem cert_iff : cert c d e A x l q t ↔
    ∀ V S, fits d x t (deadline q) V → fits e x t (deadline q) S →
      paid c (join (A,V)) l q S := by
  refine ⟨fun hu V S hv hs => ?_,fun hu _ _ _ _ => hu _ _⟩
  obtain ⟨v,vb,ve⟩ := bit_cover V (deadline q)
  obtain ⟨s,sb,se⟩ := bit_cover S (deadline q)
  exact (hu v vb s sb (hv.change (Agree.symm ve)) (hs.change (Agree.symm se))).change
    ((Agree.refl _ A).weave ve) se

theorem cert.sound (hu : cert c d e A x l q t) (hv : computes d x V) (hs : computes e x S) :
    paid c (join (A,V)) l q S :=
  cert_iff.mp hu _ _ (hv.fits _ _) (hs.fits _ _)

theorem cert.localize (hu : cert c d e A x l q t) (he : Agree t x y) :
    cert c d e A y l q t := fun v hv s hs h₁ h₂ =>
  hu v hv s hs (h₁.restrict he.symm) (h₂.restrict he.symm)

theorem cert.grow (hu : cert c d e A x l q t) (ht : t ≤ k) :
    cert c d e A x l q k := fun v hv s hs h₁ h₂ =>
  hu v hv s hs (h₁.weaken ht) (h₂.weaken ht)

theorem cert_of_outputs (hv : writes d x t (deadline q) V)
    (hs : writes e x t (deadline q) S) (hp : paid c (join (A,V)) l q S) :
    cert c d e A x l q t := by
  apply cert_iff.mpr
  intro v s h₁ h₂
  exact hp.change ((Agree.refl _ A).weave (h₁.forced hv)) (h₂.forced hs)

theorem cert_complete (hv : computes d x V) (hs : computes e x S) :
    (∃ t, cert c d e A x l q t) ↔ paid c (join (A,V)) l q S := by
  refine ⟨fun ⟨_,hu⟩ => hu.sound hv hs,fun hp => ?_⟩
  obtain ⟨i,h₁⟩ := hv.prefix (deadline q)
  obtain ⟨j,h₂⟩ := hs.prefix (deadline q)
  exact ⟨i+j,cert_of_outputs (h₁.grow (by omega)) (h₂.grow (by omega)) hp⟩

/-- Left-associated joins, with two possibly partial output programs. -/
def input (A G r : Tape) := join (join (A,G),r)

theorem input_agree (hg : Agree t G y) (hr : Agree t r z) :
    Agree t (input A G r) (input A y z) :=
  ((Agree.refl _ A).weave hg).weave hr

theorem cert_rectangle (hu : cert c d e A (input A G r) l q t) (hg : Agree t G y)
    (hr : Agree t r z) : cert c d e A (input A y z) l q t :=
  hu.localize (input_agree hg hr)

/-- Every total good sample supplies finite certificates at all sufficiently
    large common forward deadlines, with reverse deadline kept fixed. -/
theorem finite_witness (hv : computes d (input A G r) V)
    (hs : computes e (input A G r) S)
    (hk : Agree (width q) G (target q).testBit)
    (hw : writes c (input A V S) (deadline q) (width q) G)
    (hm : fairHaar (hit c (join (A,V)) (width q) G) < fairTestBudget l) :
    ∃ t, ∀ t' ≥ t, ∀ y z, Agree t' G y → Agree t' r z →
      cert c d e A (input A y z) l q t' := by
  have small : cheap c (join (A,V)) l (width q) G (deadline q) :=
    lt_of_le_of_lt (measure_mono (subset_iUnion _ _)) hm
  have hp : paid c (join (A,V)) l q S :=
    ⟨(cheap_congr c (Agree.refl _ _) hk).mp small,hw.target hk⟩
  obtain ⟨t,ht⟩ := (cert_complete hv hs).mpr hp
  exact ⟨t,fun _ h _ _ hy hz => cert_rectangle (ht.grow h) hy hz⟩

end
end LeastPredecessor.Upper
