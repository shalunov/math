import IU222FiniteVariation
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

def allJumps (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (z : N M) := JumpTest P X Y T (lo (lo z)) (lo (hi (lo z))) (hi (hi (lo z))) (hi z)

theorem allRanksD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    {i o d b j : Γ → N M} {r : Γ → Real M} (l : Num A i) (m : Num A o) (n : Num A d)
    (u : Num A b) (w : Num A j) (a : RV A r) :
    Num A (fun z => digitRanks P X Y T (i z) (b z) (o z) (d z) (j z) (r z)) :=
  minD (P:=fun z h => ¬Predicts P X Y T (i z) h (b z) (baseAt (o z) (d z) (j z)) (r z))
    (predictsD p x y t l.up (Num.norm (V.last _)) u.up (baseD m.up n.up w.up) a.up).neg

theorem allJumpsD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) : ChoiceDef M (allJumps P X Y T) := by
  intro Γ A z r h v
  let g := gapD
    (allRanksD p x y t h.lo.lo h.lo.hi.lo h.lo.hi.hi h.hi.lo h.hi.hi.lo v)
    (allRanksD p x y t h.lo.lo h.lo.hi.lo h.lo.hi.hi h.hi.lo h.hi.hi.lo.s v)
  exact h.hi.hi.hi.lt (weightedD g g)

theorem uniform_jump (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i o d b j m : N M) (r : Real M) :
    layerForecast P X Y (stepSquare (digitRanks P X Y T i b o d)) o d b j m r =
      lowerRank P X Y (allJumps P X Y T) (cp (cp i (cp o d)) (cp b (cp j m))) b (baseAt o d j) r := by
  simp only [jump_read,lowerRank,rankAt,Predicts,EventuallyAbove,forecast,allJumps,lo_cp,hi_cp]

theorem uniformJumpsD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    {i o d b j : Γ → N M} {r : Γ → Real M} (l : Num A i) (m : Num A o) (n : Num A d)
    (u : Num A b) (w : Num A j) (a : RV A r) :
    Num A (fun z => predictable P X Y (stepSquare (digitRanks P X Y T (i z) (b z) (o z) (d z)))
      (o z) (d z) (b z) (square (b z)) (j z) (r z)) := by
  apply Num.iter (s:=fun z q v => plus v (layerForecast P X Y
    (stepSquare (digitRanks P X Y T (i z) (b z) (o z) (d z))) (o z) (d z) (b z) (j z) q (r z)))
    (Num.const _) (weightedD u u)
  let q := (Num.norm (V.last A)).up
  simp only [uniform_jump]
  exact (Num.norm (V.last A.up)).add (lowerRankD p x y (allJumpsD p x y t)
    (((l.cp (m.cp n)).up.up).cp (u.up.up.cp (w.up.up.cp q))) u.up.up
    (baseD m.up.up n.up.up w.up.up) a.up.up)

theorem uniformVarD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    {i o d b j : Γ → N M} {r : Γ → Real M} (l : Num A i) (m : Num A o) (n : Num A d)
    (u : Num A b) (w : Num A j) (a : RV A r) :
    Num A (fun z => conditionalVariation P X Y T (i z) (o z) (d z) (b z) (b z) (j z) (r z)) := by
  apply Num.iter (s:=fun z q v => plus v (predictable P X Y
    (stepSquare (digitRanks P X Y T (i z) (b z) (o z) (d z))) (o z) (d z) (b z)
      (square (b z)) q (r z))) (Num.const _) w
  exact (Num.norm (V.last A.up)).add
    (uniformJumpsD p x y t l.up.up m.up.up n.up.up u.up.up (Num.norm (V.last A)).up a.up.up)

end IU222FO.Decode
