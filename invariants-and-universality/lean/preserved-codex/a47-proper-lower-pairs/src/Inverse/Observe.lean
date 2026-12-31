import Inverse.WeakThree
import CohenInternal.Pull
import LeastPredecessor.Internal.Bridge
open LeastPredecessor.Internal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {U₀ V₀ : N M → Real M} {h : Fn M}

/-- All three program numbers may vary with the input. -/
theorem variableWrites (p : Computes (bit B) a) (u : Digits B U₀)
    (t : Computes (bit B) b) (k : Computes (bit B) c) (v : Digits B V₀) :
    Check (bit B) (fun i => writes (a i) (U₀ i) (b i) (c i) (V₀ i)) := by
  unfold writes
  apply checkEvery _ k
  unfold out
  apply checkSome _ (t.ap ident.left)
  exact (varyingVerified (u.pre ident.left.left) ident.right).both
    (Finite.rowPC ident.right (p.ap ident.left.left) ident.left.right
      (v.get ident.left.left ident.left.right))

theorem variableAccept (u : Digits B U₀) (v : Computes (bit B) a) (z : Computes (bit B) b) :
    Check (bit B) (fun i => Joint.Accept (U₀ i) (a i) (b i)) := by
  apply (Joint.accept_check (u.tab z.left) v z).congr
  exact fun _ => (Joint.accept_local (sample_agrees _ _) _).symm

theorem joint_iff : Joint.JointOpen X i Z ↔ ∃ w, Joint.Accept X i w ∧ InCyl Z w := by
  constructor
  · rintro ⟨v,w,e,p,q,t⟩
    exact ⟨w,(Joint.accept_local (e ▸ p.same (sample_mem v) : Agree X (sample v) (lo w)) i).mpr q,t⟩
  rintro ⟨w,h,l⟩
  exact ⟨Cyl X (lo w),w,lo_tab _ _,own _ _,(Joint.accept_local (sample_agrees _ _) _).mp h,l⟩

def tape₁ (w : N M) := sample (lo (hi (hi w)))
def tape₂ (w : N M) := sample (lo (hi (hi (hi w))))
def span₀ (w : N M) := lo (hi w)
def token (w : N M) := hi (hi (hi (hi w)))

/-- The witness carries finite forward computation certificates at a
single common time, and supplies both prefixes for subsequent tests. -/
def capture (T : Real M) (i w : N M) :=
  writes (lo i) T (lo w) (span₀ w) (tape₁ w) ∧
  writes (lo (hi i)) T (lo w) (span₀ w) (tape₂ w)

def affirmative (B G T : Real M) (i j w : N M) :=
  capture T i w ∧ j ≤ span₀ w ∧
    writes (lo (hi (hi i))) (join (join B (tape₁ w)) (tape₂ w)) (span₀ w) j G

def failsML (B : Real M) (i w : N M) :=
  lo (token w) ≤ span₀ w ∧ Joint.Accept (join B (tape₁ w)) (hi (hi (hi i))) (token w) ∧
    InCyl (tape₂ w) (token w)

def testOK (B G T : Real M) (i j k w : N M) :=
  capture T i w → ¬failsML B i w ∧ ¬writes j (join B (tape₁ w)) (span₀ w) k G

theorem capturePC (u : Digits B U₀) (p : Computes (bit B) a) (r : Computes (bit B) b) :
    Check (bit B) (fun z => capture (U₀ z) (a z) (b z)) :=
  (variableWrites p.left u r.left r.right.left (Digits.word r.right.right.left)).both
    (variableWrites p.right.left u r.left r.right.left (Digits.word r.right.right.right.left))

theorem affirmativePC (y : TLe X B) (g : TLe G B) (u : Digits B U₀)
    (p : Computes (bit B) a) (v : Computes (bit B) c) (r : Computes (bit B) b) :
    Check (bit B) (fun z => affirmative X G (U₀ z) (a z) (c z) (b z)) :=
  (capturePC u p r).both ((Check.le v r.right.left).both
    (variableWrites p.right.right.left (((Digits.fixed y).weave
      (Digits.word r.right.right.left)).weave (Digits.word r.right.right.right.left))
      r.right.left v (Digits.fixed g)))

theorem testOKPC (y : TLe X B) (g : TLe G B) (u : Digits B U₀)
    (p : Computes (bit B) a) (v : Computes (bit B) c) (k : Computes (bit B) h)
    (r : Computes (bit B) b) :
    Check (bit B) (fun z => testOK X G (U₀ z) (a z) (c z) (h z) (b z)) := by
  have l := (Digits.fixed y).weave (Digits.word r.right.right.left)
  have w := r.right.right.right.right
  apply Finite.impliesPC (capturePC u p r)
  exact ((Check.le w.left r.right.left).both
    ((variableAccept l p.right.right.right w).both
      (inCylPC r.right.right.right.left w))).neg.both
        (variableWrites v l r.right.left k (Digits.fixed g)).neg

end Inverse
