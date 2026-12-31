import MartinLR.Recovery.LimitPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}

def Matrix (M : Model.{u}) (T : N M → Fn M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J : Γ → N M},
    Num A I → Num A J → Num A (fun z => T (I z) (J z))

variable {T : N M → Fn M}

theorem row_in (e : Matrix M T) (j : N M) : Inside (T j) :=
  graph_exists (e (Num.const j) (Num.norm (V.root M)))

theorem col_in (e : Matrix M T) (i : N M) : Inside (fun j => T j i) :=
  graph_exists (e (Num.norm (V.root M)) (Num.const i))

theorem partialD (e : Matrix M T) (j : Num A J) (n : Num A I) :
    Num A (fun z => accum (T (J z)) (I z)) :=
  sumD (F:=fun z => T (J z)) n (e j.up (Num.norm (V.last A)))

theorem partial_in (e : Matrix M T) (n : N M) : Inside (fun j => accum (T j) n) :=
  graph_exists (partialD e (Num.norm (V.root M)) (Num.const _))

theorem exchange (e : Matrix M T) (k n : N M) :
    accum (fun j => accum (T j) n) k =
    accum (fun i => accum (fun j => T j i) k) n := by
  have r : Matrix M (fun i j => T j i) := fun i j => e j i
  apply D.ind (r:=fun m => accum (fun j => accum (T j) m) k =
    accum (fun i => accum (fun j => T j i) k) m) _ _ _ n
  · let m := Num.norm (V.root M)
    exact (sumD (F:=fun z j => accum (T j) (asN M z)) (Num.const k)
      (partialD e (Num.norm (V.last (base M))) m.up)).eq (accumD (partial_in r k) m)
  · have h : (fun j => accum (T j) 0) = fun _ => 0 :=
      funext fun j => accum_zero (row_in e j)
    rw [h,accum_zero (partial_in r k)]
    change times 0 k = 0
    rw [times_comm,times_zero]
  intro m h
  have a : (fun j => accum (T j) (S m)) = fun j => plus (accum (T j) m) (T j m) :=
    funext fun j => accum_s (row_in e j) _
  rw [a,sum_add (partial_in e m) (col_in e m),h,accum_s (partial_in r k)]

def weighted (f g : Fn M) (j i : N M) := if g i = j then f i else 0

theorem weightedD (a : Inside f) (b : Inside g) : Matrix M (weighted f g) :=
  fun j i => Num.cond (((FnV.fixed b).call i).eq j) ((FnV.fixed a).call i) (Num.const _)

theorem group_bound (a : Inside f) (b : Inside g) (k n : N M) :
    accum (fun j => accum (weighted f g j) n) k ≤ accum f n := by
  have h : Matrix M (weighted f g) := weightedD a b
  rw [exchange h]
  apply sum_le (partial_in (T:=fun i j => weighted f g j i) (fun i j => h j i) k) a
  intro i _
  have u := Listing.Lottery.sigma_single (i:=g i) (col_in h i) (const_in 0) (f i)
    (fun j l => by rw [weighted,ite_eq_right (Ne.symm l)];exact refl _)
    (by rw [weighted,ite_eq_left rfl,zp];exact refl _) k
  have z : Listing.Lottery.sigma k (fun _ => (0:N M)) = 0 := by
    change times 0 k = 0
    rw [times_comm,times_zero]
  rw [z,zp] at u
  exact u
end MartinLR.Recovery.Hidden
