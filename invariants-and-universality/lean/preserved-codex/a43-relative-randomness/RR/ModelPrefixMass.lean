import RR.ModelFlipCube
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

def patch (n : N M) (x y : Real M) := fill (fun k => k < n) x y

theorem patchD {I : Γ → N M} {X : Γ → Real M} (n : Num A I) (x : RV A X) (y : RV A Y) :
    RV A (fun z => patch (I z) (X z) (Y z)) :=
  let a := Num.norm (V.last A)
  FnV.tape (Num.cond (a.lt n.up) (bitD x.up a) (bitD y.up a))

theorem patch_bit (n : N M) (x y : Real M) (k : N M) :
    bit (patch n x y) k = if k < n then bit x k else bit y k :=
  fill_bit (fun i => i.lt (Num.const _)) _ _ _

theorem patch_local (n : N M) (x : Real M) (v : Window k F) :
    Window k (fun y => F (patch n x y)) := by
  intro y z t
  apply v
  intro i l
  rw [patch_bit,patch_bit,t i l]

def cond (c : Coins m) (F : Real M → N M) (n : N M) (x : Real M) :=
  mass c (fun y => F (patch n x y))

theorem condD (c : Coins m) (u : Measured F) {I : Γ → N M} (i : Num A I) (y : RV A Y) :
    Num A (fun z => cond c F (I z) (Y z)) :=
  massD c (f:=fun z b => F (patch (I z) (Y z) b))
    (u (patchD i.up y.up (pointD c (Num.norm (V.last _)))))

theorem cm (c : Coins m) (u : Measured F) (i : N M) : Measured (cond c F i) :=
  fun y => condD c u (Num.const _) y

theorem cw (c : Coins m) (F : Real M → N M) (i : N M) : Window i (cond c F i) := by
  intro x y e
  have a (z) : patch i x z = patch i y z := by
    apply Real.by_bit
    intro k
    rw [patch_bit,patch_bit]
    split
    · rename_i t
      exact e k t
    rfl
  simp only [cond,a]

theorem cond_zero (c : Coins m) (F : Real M → N M) (x : Real M) :
    cond c F 0 x = mass c F := by
  have e (y) : patch 0 x y = y :=
    Real.by_bit (fun i => by rw [patch_bit,ite_eq_right (lt0 _)])
  simp only [cond,e]

theorem cond_full (c : Coins m) (v : Window n F) (x : Real M) :
    cond c F n x = times m (F x) := by
  have e (y) : F (patch n x y) = F x :=
    v _ _ (fun i t => by rw [patch_bit,ite_eq_left t])
  simp only [cond,e]
  rfl

theorem pair_patch (i : N M) (F : Real M → N M) (x y : Real M) :
    plus (F (patch (S i) x y)) (F (patch (S i) (flip i x) y)) =
    plus (F (patch i x y)) (F (patch i x (flip i y))) := by
  have t (z w) (e : bit z i = bit w i)
      (a : ∀ j, j < i → bit z j = bit x j)
      (b : ∀ j, i < j → bit w j = bit y j) :
      patch (S i) z y = patch i x w := by
    apply Real.by_bit
    intro j
    rw [patch_bit,patch_bit]
    rcases total j i with (rfl|l)|l
    · rw [ite_eq_left (next _),ite_eq_right (fun q => ne_of_lt q rfl),e]
    · rw [ite_eq_left (trans l (next _)),ite_eq_left l,a _ l]
    rw [ite_eq_right (fun g => ne_of_lt (llt (ltS.mp g) l) rfl),
      ite_eq_right (fun g => ne_of_lt (trans g l) rfl),b _ l]
  have a (j) (l : j < i) : bit (flip i x) j = bit x j := by
    rw [flip_bit,ite_eq_right (ne_of_lt l)]
  have b (j) (l : i < j) : bit (flip i y) j = bit y j := by
    rw [flip_bit,ite_eq_right (fun e => ne_of_lt l e.symm)]
  by_cases e : bit x i = bit y i
  · rw [t x y e (fun _ _ => rfl) (fun _ _ => rfl),
      t _ _ (by rw [flip_bit,flip_bit,e]) a b]
  have q : bit x i = bit (flip i y) i ∧ bit (flip i x) i = bit y i := by
    rw [flip_bit,flip_bit]
    rcases alternatives x i with u|u <;> rcases alternatives y i with v|v <;>
      simp [u,v,other,unit_ne,Ne.symm unit_ne] at e ⊢
  rw [t _ _ q.1 (fun _ _ => rfl) b,t _ _ q.2 a (fun _ _ => rfl),comm]

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
