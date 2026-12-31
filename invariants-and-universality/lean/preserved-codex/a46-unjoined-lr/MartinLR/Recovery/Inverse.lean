import MartinLR.Recovery.Separation
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

variable {D T U₀ V₀ : N M}

theorem exists_separated (u : Strip k r) (v : Strip k s)
    (h : MartinLof x r ∨ MartinLof x s) (t : r ≠ s) :
    ∃ i, Separated i r s ∨ Separated i s r := by
  have a : ∃ i, rank r i ≠ rank s i := by
    apply Classical.byContradiction
    intro b
    exact t (Real.by_bit fun i => rank_eq_agree
      (not_not.mp (fun q => b ⟨S i,q⟩)) i (next _))
  obtain ⟨i,e⟩ := a
  rcases split_lt (rank r i) (rank s i) with l|l
  · obtain ⟨j,b⟩ := not_adjacent l h
    exact ⟨plus k j,.inl ⟨strip_mono u (leP ..),strip_mono v (leP ..),
      separated_later b (leQ ..)⟩⟩
  have d : rank s i < rank r i := (split_lt _ _).resolve_right fun q => e (anti q l)
  obtain ⟨j,b⟩ := not_adjacent d h.symm
  exact ⟨plus k j,.inr ⟨strip_mono v (leP ..),strip_mono u (leP ..),
    separated_later b (leQ ..)⟩⟩

def Admissible (r s : Real M) (n L R w : N M) :=
  Level (ev n) w ∧
  Box (pow n) (front n w) (hidden n w) L (rank r n) ∧
  Box (pow n) (front n w) (hidden n w) R (rank s n)

theorem admissibleD (r s : Real M) (n L R : N M) :
    LocalPred M (Admissible r s n L R) :=
  fun x => (IU821FO.levelD (Num.const _) x).and
    ((boxD (Num.const _) (frontD n x) (hiddenD n x) (Num.const _) (Num.const _)).and
      (boxD (Num.const _) (frontD n x) (hiddenD n x) (Num.const _) (Num.const _)))

theorem pair_close (h : Separated i r s ∨ Separated i s r) (l : i ≤ n)
    (u : Admissible r s n L R X) (v : Admissible r s n L R Y) :
    front n X ≤ front n Y +ₙ joint (pow i) ∧ hidden n X ≤ hidden n Y +ₙ joint (pow i) := by
  have p {r s : Real M} {L R : N M} (h : Separated i r s)
      (u : Admissible r s n L R X) (v : Admissible r s n L R Y) :
      front n X ≤ front n Y +ₙ joint (pow i) ∧ hidden n X ≤ hidden n Y +ₙ joint (pow i) := by
    obtain ⟨d,e⟩ := split_scaled h.2.2 l
    have g := rank_later (trans (next _) h.2.2) l
    exact joint_bound (pow_pos _) (rank_bound r _) (rank_bound s _) (strip_scaled h.1 l)
      (strip_scaled h.2.1 l) (fill (le_of_lt g)).symm d e
      (le_of_lt (rank_bound _ _)) (le_of_lt (rank_bound _ _))
      (le_of_lt (rank_bound _ _)) (le_of_lt (rank_bound _ _)) u.2.1 v.2.1 u.2.2 v.2.2
  exact h.elim (fun b => p b u v) (fun b => p (L:=R) (R:=L) b
    ⟨u.1,u.2.2,u.2.1⟩ ⟨v.1,v.2.2,v.2.1⟩)

def offset (X Y D : N M) := IU823FO.cut (X +ₙ D) Y

theorem offset_bound (e : X ≤ Y +ₙ D) (t : Y ≤ X +ₙ D) : offset X Y D ≤ ev D := by
  apply drop_add (a:=Y)
  rw [offset,fill t,ev,←add_assoc]
  exact monoL _ e

theorem offset_inj (e : Y ≤ X +ₙ D) (t : Y ≤ Z +ₙ D)
    (u : offset X Y D = offset Z Y D) : X = Z := by
  have w := congrArg (plus Y) u
  rw [offset,offset,fill e,fill t,comm X D,comm Z D] at w
  exact cancel w
end Triangle
end MartinLR.Recovery
