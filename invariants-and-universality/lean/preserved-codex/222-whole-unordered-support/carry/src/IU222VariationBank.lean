import IU222ConditionalVariation
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}

def JumpTest (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i o d z : N M) (r : Real M) :=
  hi (hi z) < stepSquare (digitRanks P X Y T i (lo z) o d) (lo (hi z)) r

theorem ranksD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    (i o d : N M) {b j : Γ → N M} {r : Γ → Real M} (u : Num A b) (w : Num A j) (a : RV A r) :
    Num A (fun z => digitRanks P X Y T i (b z) o d (j z) (r z)) :=
  minD (P:=fun z h => ¬Predicts P X Y T i h (b z) (baseAt o d (j z)) (r z))
    (predictsD p x y t (Num.const _) (Num.norm (V.last _)) u.up
      (baseD (Num.const _) (Num.const _) w.up) a.up).neg

theorem jumpD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    (i o d : N M) : ChoiceDef M (JumpTest P X Y T i o d) :=
  fun z r =>
    let s := gapD (ranksD p x y t i o d z.lo z.hi.lo r)
      (ranksD p x y t i o d z.lo z.hi.lo.s r)
    z.hi.hi.lt (weightedD s s)

theorem jump_read (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i o d b j m : N M) (r : Real M) :
    layerForecast P X Y (stepSquare (digitRanks P X Y T i b o d)) o d b j m r =
      lowerRank P X Y (JumpTest P X Y T i o d) (cp b (cp j m)) b (baseAt o d j) r := by
  simp only [layerForecast,lowerRank,rankAt,Predicts,EventuallyAbove,forecast,JumpTest,lo_cp,hi_cp]

theorem jumpsD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    (i o d : N M) {b j : Γ → N M} {r : Γ → Real M} (u : Num A b) (w : Num A j) (a : RV A r) :
    Num A (fun z => predictable P X Y (stepSquare (digitRanks P X Y T i (b z) o d))
      o d (b z) (square (b z)) (j z) (r z)) := by
  apply Num.iter (s:=fun z m v => plus v (layerForecast P X Y
    (stepSquare (digitRanks P X Y T i (b z) o d)) o d (b z) (j z) m (r z)))
    (Num.const _) (weightedD u u)
  let m := (Num.norm (V.last A)).up
  simp only [jump_read]
  exact (Num.norm (V.last A.up)).add (lowerRankD p x y (jumpD p x y t i o d)
    (u.up.up.cp (w.up.up.cp m)) u.up.up
    (baseD (Num.const _) (Num.const _) w.up.up) a.up.up)

theorem variationBankD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i o d : N M) {b j : Γ → N M} {r : Γ → Real M}
    (u : Num A b) (w : Num A j) (a : RV A r) :
    Num A (fun z => conditionalVariation P X Y T i o d (b z) (b z) (j z) (r z)) := by
  apply Num.iter (s:=fun z m v => plus v (predictable P X Y
    (stepSquare (digitRanks P X Y T i (b z) o d)) o d (b z) (square (b z)) m (r z)))
    (Num.const _) w
  exact (Num.norm (V.last A.up)).add
    (jumpsD p x y t i o d u.up.up (Num.norm (V.last A)).up a.up.up)

end IU222FO.Decode
