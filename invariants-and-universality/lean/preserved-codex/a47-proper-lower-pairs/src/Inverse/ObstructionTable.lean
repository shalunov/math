import Inverse.Observe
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

/-- Each j requests both the first j digits of the positive reduction
and a finite failure length for the j-th forbidden reduction. -/
def validates (B G T : Real M) (i j m n : N M) :=
  (lo m ≤ n → affirmative B G T i j (lo m)) ∧
    ∀ w, w < n → testOK B G T i j (hi m) w

def report (B G Y : Real M) (a n : N M) (R : Real M) :=
  ¬validates B G (join Y R) (lo a) (lo (hi a)) (hi (hi a)) n

theorem reportPC (p : TLe B Y) (q : TLe G Y) : finitePC Y (report B G Y) := by
  intro a b c i n z
  have t := (Digits.fixed (TLe.refl Y)).weave (Digits.word z)
  unfold report validates
  apply Check.neg
  apply (Finite.impliesPC (Check.le i.right.right.left n)
    (affirmativePC p q t i.left i.right.left i.right.right.left)).both
  apply checkEvery _ n
  exact testOKPC p q (t.pre ident.left) (i.left.ap ident.left)
    (i.right.left.ap ident.left) (i.right.right.right.ap ident.left) ident.right

theorem reportInc (B G Y : Real M) : increasing (report B G Y) := by
  intro i n m l r u v
  exact u ⟨fun p => v.1 (ll p l),fun w e => v.2 w (tll e l)⟩

theorem capture.loc (p : capture T i w) (q : Agree T U (lo w)) :
    capture U i w := ⟨p.1.localize q,p.2.localize q⟩

theorem reportShort (B G Y : Real M) : short (report B G Y) := by
  intro a n R S h u v
  have e := weave (same Y n) h
  apply u
  constructor
  · intro l
    obtain ⟨w,s,t⟩ := v.1 l
    exact ⟨w.loc (flip (e.mono (ll (lo_le _) l))),s,t⟩
  intro w l b
  exact v.2 w l (b.loc (e.mono (ll (lo_le _) (.inr l))))

def checks (B G T : Real M) (i : N M) :=
  (∀ j, ∃ w, affirmative B G T i j w) ∧
    ∀ j, ∃ k, ∀ w, testOK B G T i j k w

theorem checks_iff : checks B G T i ↔ ∀ j, ∃ m, ∀ n, validates B G T i j m n := by
  constructor
  · rintro ⟨u,v⟩ j
    obtain ⟨w,t⟩ := u j
    obtain ⟨k,r⟩ := v j
    exact ⟨cp w k,fun n => by
      simp only [validates,lo_cp,hi_cp]
      exact ⟨fun _ => t,fun w _ => r w⟩⟩
  intro h
  constructor <;> intro j <;> obtain ⟨m,u⟩ := h j
  · exact ⟨lo m,(u _).1 (refl _)⟩
  exact ⟨hi m,fun w => (u (S w)).2 w (next _)⟩

theorem checks_sigmaFour (p : TLe B Y) (q : TLe G Y) :
    sigmaFour Y (fun z => ∃ i, checks B G (join Y z) i) := by
  obtain ⟨D₀,h,a,b,c⟩ := realize (reportPC p q) (reportShort _ _ _) (reportInc _ _ _)
  refine ⟨D₀,h,a,b,fun z => ?_⟩
  apply exists_congr
  intro i
  simp only [checks_iff,piRow,c,report,lo_cp,hi_cp,not_exists,not_not]

end Inverse
