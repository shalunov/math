import IU611ConeComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {Δ : Frame M α}

theorem pureHolds {a : α → M.obj} {s : α → Nat → M.obj} (ha : Var Δ a)
    (hs : ∀ i, Var Δ (fun x => s x i)) (φ : Formula) :
    L.Pure Δ (fun x => Holds M (Inner M (a x)) (s x) φ) := by
  induction φ generalizing α with
  | eq i j => exact L.Pure.eq (hs i) (hs j)
  | mem i j => exact L.Pure.mem (hs i) (hs j)
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp φ ψ ih jh => exact (ih ha hs).imp (jh ha hs)
  | all φ ih =>
    simp only [Holds]
    apply L.Pure.all
    have hh : Var Δ.next (fun x => a x.1) := IU622.V.up ha
    apply L.Pure.imp (pureInner hh Var.here)
    apply ih (Δ:=Δ.next) (s:=fun x => push x.2 (s x.1)) hh
    rintro (_|i)
    · exact Var.here
    exact IU622.V.up (hs i)

theorem pureRead {a u i y : α → M.obj}
    (ha : Var Δ a) (hu : Var Δ u) (hi : Var Δ i) (hy : Var Δ y) :
    L.Pure Δ (fun t => LocalAt M (a t) (u t) (i t) (y t)) := by
  apply L.Pure.and (pureInner ha hy)
  let R := fun a u i y v => Holds M (Inner M a)
    (push u (push i (push y (push M.empty (push M.one
      (push M.two (push v (env M.omega)))))))) Martin.formula
  refine L.Pure.congr (P:=fun t => ∃ v, v = M.succ M.two ∧ R (a t) (u t) (i t) (y t) v) ?_ ?_
  · apply L.Pure.ex;apply L.Pure.and (L.Pure.succ Var.here Var.two)
    unfold R
    have hh : Var Δ.next (fun x => a x.1) := IU622.V.up ha
    apply pureHolds hh
    rintro (_|_|_|_|_|_|_|l)
    · exact IU622.V.up hu
    · exact IU622.V.up hi
    · exact IU622.V.up hy
    · exact Var.zero
    · exact Var.one
    · exact Var.two
    · exact Var.here
    exact Var.omega
  exact fun _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

theorem pureSeed {u d t : α → M.obj} (hu : Var Δ u) (hd : Var Δ d) (ht : Var Δ t) :
    L.Pure Δ (fun i => Seed M (u i) (d i) (t i)) := by
  refine L.Pure.congr (P:=fun i => ∃ p, (∀ j, M.mem j p ↔ j = u i ∨ j = d i) ∧ TC M p (t i)) ?_ ?_
  · unfold TC Sets.isTrans;repeat' pureStep
  intro i
  refine ⟨?_,fun k => ⟨_,fun _ => z.pair_spec ..,k⟩⟩
  rintro ⟨p,h,k⟩
  obtain rfl := z.ext p (M.pair (u i) (d i)) (fun j => (h j).trans (z.pair_spec ..).symm)
  exact k

end IU611.Fusion
