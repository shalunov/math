import RR.ModelAmplify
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

variable {b r t h l d g : N M}

def tiles (a : Fn M) (r t : N M) (i : N M) := stretch (S (stretch (a i) r)) t

theorem tiles_in (u : Inside a) (r t : N M) : Inside (tiles a r t) :=
  graph_exists (stretchD (stretchD ((FnV.fixed u).call (Num.norm (V.root M)))
    (Num.const _)).s (Num.const _))

theorem tiles_sum (u : Inside a) (n r t : N M) :
    sigma n (tiles a r t) = stretch (plus (stretch (sigma n a) r) n) t := by
  have g := tiles_in u r t
  apply D.ind (r:=fun n => sigma n (tiles a r t) =
    stretch (plus (stretch (sigma n a) r) n) t) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (sigmaD i (FnV.fixed g)).eq
      (stretchD ((stretchD (sigmaD i (FnV.fixed u)) (Num.const _)).add i) (Num.const _))
  · rw [sigma0 g,sigma0 u,zero_stretch,p0,zero_stretch]
  intro i z
  rw [sigmaS g,sigmaS u,z,tiles,←stretch_add,stretch_add (sigma i a) (a i),←plus_one (stretch (a i) _),
    add_swap,plus_one]

theorem reduce_tiles (u : Inside a) {x y : N M} (e : n = pow h)
    (z : Debit l x y (plus (plus (plus b (plus g h)) t) d)
      (sigma n (tiles a (plus g h) t))) :
    Debit l x y (plus (plus b d) g) (S (stretch (sigma n a) g)) := by
  have w : plus (plus (plus b (plus g h)) t) d =
      plus (plus (plus (plus b d) g) h) t := by
    rw [add_assoc _ t,comm t d,←add_assoc,add_assoc b,comm (plus g h),
      ←add_assoc b d,←add_assoc]
  rw [w,tiles_sum u] at z
  have v := z.less
  apply Debit.less (l:=h)
  have j : stretch (S (stretch (sigma n a) g)) h = plus (stretch (sigma n a) (plus g h)) n := by
    rw [←plus_one (stretch _ _),stretch_add,stretch_assoc]
    exact congrArg (plus _) e.symm
  rwa [j]

variable {D : Moves M} {B C : Bi M}
variable {L K : N M → N M → Real M}
variable {Z : Real M → Prop}

theorem paired_debit (q : Op M) (c : Coins D.m)
    (p : Coins (pow (plus (plus b (plus g h)) t)))
    (u : Inside a) (e : D.m = pow d) (s : eight D.m = pow h)
    (v : p.width = plus (plus b (plus g h)) t)
    (y : Paired c (child D q B x) (child D q C x) (eight D.m) (five D.m) k
      (boost (plus b (plus g h))) p L K)
    (z : Region M Z) (j : Inc Z) (o : Grid.blockDepth c p (eight D.m) ≤ l)
    (w : ∀ i, i < eight D.m → Discrepancy (B (D.T i x)) (C (D.T i x)) b (a i)) :
    Debit l (size (fun y => Z (finiteStream c p L (eight D.m) (five D.m) y)) l)
      (size (fun y => Z (finiteStream c p K (eight D.m) (five D.m) y)) l)
      (plus (plus b d) g) (S (stretch (sigma (eight D.m) a) g)) := by
  obtain ⟨E,bound,hit⟩ := y.2.2.1
  have pr := pair_count c p y z j (tiles_in u (plus g h) t)
    (fun i a => child_price (w i a) y.1 y.2.1 (cheaper bound (leP _ _)) hit a v) o
  have r := Grid.cylinder_total c p o
  rw (occs:=.pos [2]) [e] at r
  apply reduce_tiles (t:=t) u s
  exact normalize _ _ _ _ _ _ _ _ r pr

end Shift
end Lottery
end Listing
end RR.Internal
