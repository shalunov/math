import IU222DigitCandidates
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M} {o d : N M} {f : Fn M}

/-- Rounded quantities at a common scale. The branch parameter u is
a whole digit word. The sample determines only the preceding prefix. -/
def digitScore (P : Real M → Prop) (X Y : Real M → Real M)
    (o d b j u : N M) (r : Real M) :=
  digitRanks P X Y (digitTest X) (digitQuery o d j u) b o d j r

def scoreGap (P : Real M → Prop) (X Y Z : Real M → Real M)
    (o d b j u : N M) (r : Real M) :=
  square (gap (digitScore P X Y o d b j u r) (digitScore P X Z o d b j u r))

def rowGap (P : Real M → Prop) (X Y Z : Real M → Real M)
    (o d b : N M) (f : Fn M) (j : N M) :=
  tally (fun i => scoreGap P X Y Z o d b j (f i)) (pow d)

def distanceSum (P : Real M → Prop) (X Y Z : Real M → Real M)
    (o d b : N M) (f : Fn M) := tally (rowGap P X Y Z o d b f)

def SquareChange (P : Real M → Prop) (X Y Z : Real M → Real M)
    (o d : N M) (f : Fn M) (r : Real M) :=
  P r → ∃ c, ∀ n, ∃ m, ∀ b, m ≤ b →
    distanceSum P X Y Z o d b f n r ≤ weighted c (square b)

theorem scoreD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d : N M) {b j u : Γ → N M} {r : Γ → Real M}
    (v : Num A b) (l : Num A j) (q : Num A u) (w : RV A r) :
    Num A (fun t => digitScore P X Y o d (b t) (j t) (u t) (r t)) :=
  allRanksD p x y (digitTests x) (((Num.const o).cp (Num.const d)).cp (l.cp q))
    (Num.const _) (Num.const _) v l w

theorem scoreGapD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (z : SignalD M Z)
    (o d : N M) {b j u : Γ → N M} {r : Γ → Real M}
    (v : Num A b) (l : Num A j) (q : Num A u) (w : RV A r) :
    Num A (fun t => scoreGap P X Y Z o d (b t) (j t) (u t) (r t)) :=
  let a := gapD (scoreD p x y o d v l q w) (scoreD p x z o d v l q w)
  weightedD a a

theorem rowGapD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (z : SignalD M Z)
    (o : N M) (h : Chart d f) {b j : Γ → N M} {r : Γ → Real M}
    (v : Num A b) (l : Num A j) (w : RV A r) :
    Num A (fun t => rowGap P X Y Z o d (b t) f (j t) (r t)) := by
  apply Num.iter (s:=fun t i a => plus a (scoreGap P X Y Z o d (b t) (j t) (f i) (r t)))
    (Num.const _) (Num.const _)
  exact (Num.norm (V.last A.up)).add (scoreGapD p x y z o d v.up.up l.up.up
    ((FnV.fixed h.1).call (Num.norm (V.last A)).up) w.up.up)

theorem distanceSumD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (z : SignalD M Z)
    (o : N M) (h : Chart d f) {b n : Γ → N M} {r : Γ → Real M}
    (v : Num A b) (l : Num A n) (w : RV A r) :
    Num A (fun t => distanceSum P X Y Z o d (b t) f (n t) (r t)) := by
  apply Num.iter (s:=fun t j a => plus a (rowGap P X Y Z o d (b t) f j (r t)))
    (Num.const _) l
  exact (Num.norm (V.last A.up)).add (rowGapD p x y z o h v.up.up (Num.norm (V.last A)).up w.up.up)

theorem squareChangeD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (z : SignalD M Z)
    (o : N M) (h : Chart d f) : Region M (SquareChange P X Y Z o d f) := by
  intro Γ A r v
  let c := (Num.norm (V.last A)).up.up.up
  let n := (Num.norm (V.last A.up)).up.up
  let m := (Num.norm (V.last A.up.up)).up
  let b := Num.norm (V.last A.up.up.up)
  exact (p v).imp (D.exN (D.allN (D.exN (D.allN ((m.le b).imp
    ((distanceSumD p x y z o h b n v.up.up.up.up).le (weightedD c (weightedD b b))))))))

end IU222FO.Decode
