import RR.ModelErrorTail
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

open Trial
variable {I J : Γ → N M} {X : Γ → Real M} {H : Γ → M.obj}
variable {G G' : Real M → Prop}

def left (P : N M → Real M → Prop) (t : N M) (x : Real M) := ¬P t x
theorem leftR (u : ChoiceDef M P) (t : N M) : Region M (left P t) :=
  fun x => (u (Num.const _) x).neg

theorem varSeed (p : ChoiceDef M P) (i : Num A I) (x : RV A X) :
    Num A (fun z => seed (P (I z)) (X z)) :=
  Num.cond (p i x) (Num.const _) (Num.const _)

theorem varFlow (a : Moves M) (p : ChoiceDef M P) (i : Num A I) (h : V A H)
    (x : RV A X) : Num A (fun z => flow a (P (I z)) (chargeAt M (H z)) (X z)) :=
  Num.cond (p i x) (Num.const _) (sigmaD (F:=fun z j => chargeAt M (H z) (a.T j (X z)))
    (Num.const _) (chargeD h.up (a.stepD (Num.norm (V.last _)) x.up)))

theorem anyTracked (a : Moves M) (p : ChoiceDef M P) (i : Num A I) (j : Num A J)
    (h : V A H) : D A (fun z => Tracked a (P (I z)) (J z) (H z)) := by
  apply D.and
  · apply allR
    let x := RV.view (V.last A)
    exact (atD h.up (Num.const _) x).eq (varSeed p i.up x)
  apply D.allN
  let k := Num.norm (V.last A)
  apply D.imp (k.lt j.up)
  apply allR
  let y := RV.view (V.last A.up)
  exact (atD h.up.up k.s.up y).eq (varFlow a p i.up.up (h.up.up.rd k.up.v) y)

theorem familyErr (a : Moves M) (p : ChoiceDef M P) (i : Num A I) (j : Num A J)
    (x : RV A X) : Num A (fun z => err a (left P (I z)) (J z) (X z)) := by
  apply Num.pick
  apply D.ex
  let h := V.last A.up
  exact (anyTracked a (P:=left P) (fun t y => (p t y).neg) i.up.up j.up.up h).and
    ((Num.norm (V.last A)).up.eq (atD h j.up.up x.up.up))

theorem err_mono (a : Moves M) (u : Region M G) (v : Region M G')
    (l : ∀ x, G' x → G x) (n : N M) :
    ∀ x, err a G n x ≤ err a G' n x := by
  apply D.ind (r:=fun j => ∀ x, err a G j x ≤ err a G' j x) _ _ _ n
  · apply allR
    let i := (Num.norm (V.root M)).up
    let x := RV.view (V.last (base M))
    exact (errD a u i x).le (errD a v i x)
  · intro x
    rw [err0 a u,err0 a v,seed,seed]
    by_cases h : G x
    · rw [ite_eq_left h];exact zle _
    rw [ite_eq_right h,ite_eq_right (fun e => h (l x e))]
    exact refl _
  intro j h x
  rw [errS a u,errS a v,flow,flow]
  by_cases t : G x
  · rw [ite_eq_left t];exact zle _
  rw [ite_eq_right t,ite_eq_right (fun e => t (l x e))]
  exact sigma_mono (err_inside a u _ _) (err_inside a v _ _) (fun _ _ => h _)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
