import Directed.CubeDrops
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}

structure Mirror (M : Model.{u}) where
  run : Real M → Real M
  read : Transform run
  twice (x : Real M) : run (run x) = x
  near (x y : Real M) (n : N M) : Agree x y n → Agree (run x) (run y) n

def pullW (T : Mirror M) (A : Weight c) : Weight c where
  val x := A.val (T.run x)
  read x := A.read (T.read x)
  win x y h := A.win _ _ (T.near x y _ h)

def actW (T : Mirror M) (U : Wave c) : Wave c := ⟨pullW T U.pos,pullW T U.neg⟩

theorem pull_twice (T : Mirror M) (A : Weight c) : pullW T (pullW T A) = A := by
  cases A
  simp only [pullW,T.twice]

theorem inner_mirror (T : Mirror M) (A B : Weight c) :
    inner (pullW T A) (pullW T B) = inner A B :=
  Energy.reflect c (F:=fun x => times (A.val x) (B.val x)) (fun x => timesD (A.read x) (B.read x))
    (fun x y h => by simp only [A.win _ _ h,B.win _ _ h]) T.read T.twice
    (fun x y => T.near x y _)

theorem inner_move (T : Mirror M) (A B : Weight c) :
    inner A (pullW T B) = inner (pullW T A) B := by
  have h := inner_mirror T (pullW T A) B
  rw [pull_twice] at h
  exact h

theorem act_sq (T : Mirror M) (U : Wave c) : (actW T U).sq = U.sq := by
  have h := diff_eq (pullW T U.pos) (pullW T U.neg)
  simp only [inner_mirror] at h
  exact cancel (h.trans (diff_eq _ _).symm)

def Mode (i : N M) (U : Wave c) :=
  Tail i U.pos.val ∧ Tail i U.neg.val ∧
    ∀ x, U.pos.val x + U.pos.val (flip i x) = U.neg.val x + U.neg.val (flip i x)

theorem band_mode (A : Weight c) (i : N M) : Mode i (band A i) := by
  refine ⟨back_tail _ _ _,fun x y h => back_tail c A.val (S i) x y
    (fun _ t => h _ (ll (le_of_lt (next i)) t)),?_⟩
  intro x
  change _ = back c A.val (S i) x + back c A.val (S i) (flip i x)
  rw [(back_tail c A.val (S i)).shift (next i)]
  exact (back_pair c A.read A.win i x).symm

theorem flat_inner (A : Weight c) (h : ∀ x, A.val (flip i x) = A.val x)
    (p : Mode i U₁) : inner U₁.pos A = inner U₁.neg A :=
  Energy.dot_eq c U₁.pos.read U₁.pos.win U₁.neg.read U₁.neg.win A.read A.win i h p.2.2

theorem mode_orth (p : Mode i U₁) (h : ∀ x, V₁.pos.val (flip i x) = V₁.pos.val x)
    (t : ∀ x, V₁.neg.val (flip i x) = V₁.neg.val x) :
    cross U₁ V₁ = cross U₁ V₁.swap := by
  simp only [Wave.cross,swap,flat_inner _ h p,flat_inner _ t p]
  exact comm _ _

theorem mode_dot (p : Mode i U₁) (A : Weight c) :
    cross U₁ (band A i) + m*inner U₁.neg A =
      cross U₁ (band A i).swap + m*inner U₁.pos A := by
  have h := flat_inner (A.proj (S i)) ((back_tail c A.val (S i)).shift (next i)) p
  simp only [Wave.cross,swap,band]
  rw [h,Weight.sym U₁.pos (A.proj i),Weight.sym U₁.neg (A.proj i),
      proj_tail _ _ p.1,proj_tail _ _ p.2.1,Weight.sym A U₁.pos,Weight.sym A U₁.neg]
  grind only

end PrefixGap

end Directed
