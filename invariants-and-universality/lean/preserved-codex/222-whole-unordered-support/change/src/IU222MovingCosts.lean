import IU222DigitMotion
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E r s : Real M} {f g : Fn M} {T : N M → Real M → N M}
    {n k a b d j i u o : N M}

theorem tally_agrees {F H : N M → Real M → N M} (p : Indices M F) (q : Indices M H)
    (a : ∀ j, j < n → F j r = H j r) : tally F n r = tally H n r := by
  refine D.ind (r:=fun j => j ≤ n → tally F j r = tally H j r) ?_ ?_ ?_ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((tallyD p j (RV.const r)).eq (tallyD q j (RV.const r)))
  · intro _; rw [tally_zero p,tally_zero q]
  intro j e l
  rw [tally_s p,tally_s q,e (ll (.inr (next _)) l),a j (Sle.mp l)]

def motionCost (P : Real M → Prop) (X Y : Real M → Real M) (L : N M → Real M → Real M)
    (o d a b j u : N M) (r : Real M) :=
  square (gap (digitScore P X Y o d b j u r)
    (digitScore P X Y o d b j (moveDigit a o d j u (X r)) (L a r)))

def motionRow (P : Real M → Prop) (X Y : Real M → Real M) (L : N M → Real M → Real M)
    (o d : N M) (g : Fn M) (a b j : N M) :=
  tally (fun i => motionCost P X Y L o d a b j (g i)) (pow d)

def motionSum (P : Real M → Prop) (X Y : Real M → Real M) (L : N M → Real M → Real M)
    (o d : N M) (g : Fn M) (a b : N M) := tally (motionRow P X Y L o d g a b)

variable {P : Real M → Prop} {X Y : Real M → Real M} {L : N M → Real M → Real M}

theorem motionCostD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (l : Signals M L)
    (o d : N M) {a b j u : Γ → N M} {r : Γ → Real M}
    (h : Num A a) (v : Num A b) (w : Num A j) (z : Num A u) (m : RV A r) :
    Num A (fun t => motionCost P X Y L o d (a t) (b t) (j t) (u t) (r t)) :=
  let q := gapD (scoreD p x y o d v w z m)
    (scoreD p x y o d v w (moveDigitD o d h w z (x m)) (l h m))
  weightedD q q

theorem motionRowD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (l : Signals M L)
    (o : N M) (e : Chart d g) {a b j : Γ → N M} {r : Γ → Real M}
    (h : Num A a) (v : Num A b) (w : Num A j) (m : RV A r) :
    Num A (fun t => motionRow P X Y L o d g (a t) (b t) (j t) (r t)) := by
  apply Num.iter (s:=fun t i c => plus c (motionCost P X Y L o d
    (a t) (b t) (j t) (g i) (r t))) (Num.const _) (Num.const _)
  exact (Num.norm (V.last A.up)).add (motionCostD p x y l o d h.up.up v.up.up w.up.up
    ((FnV.fixed e.1).call (Num.norm (V.last A)).up) m.up.up)

theorem motionSumD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (l : Signals M L)
    (o : N M) (e : Chart d g) {a b j : Γ → N M} {r : Γ → Real M}
    (h : Num A a) (v : Num A b) (w : Num A j) (m : RV A r) :
    Num A (fun t => motionSum P X Y L o d g (a t) (b t) (j t) (r t)) := by
  apply Num.iter (s:=fun t i c => plus c (motionRow P X Y L o d g
    (a t) (b t) i (r t))) (Num.const _) w
  exact (Num.norm (V.last A.up)).add (motionRowD p x y l o e h.up.up v.up.up
    (Num.norm (V.last A)).up m.up.up)

def PreservesBlocks (o d a : N M) := ∀ j, AtLevel (act a) (baseAt o d j)

def MotionBound (P : Real M → Prop) (X Y : Real M → Real M) (L : N M → Real M → Real M)
    (o d : N M) (g : Fn M) (a : N M) (r : Real M) :=
  PreservesBlocks o d a → P r → ∃ c, ∀ n, ∃ m, ∀ b, m ≤ b →
    motionSum P X Y L o d g a b n r ≤ weighted c (square b)

theorem motionBoundD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (l : Signals M L)
    (o : N M) (e : Chart d g) : ChoiceDef M (MotionBound P X Y L o d g) := by
  intro Γ A a r h v
  have z : D A (fun t => PreservesBlocks o d (a t)) := by
    apply D.allN; apply allR; apply allR
    let j := baseD (Num.const o) (Num.const d) (Num.norm (V.last A)).up.up
    let s := (RV.view (V.last A.up)).up
    let t := RV.view (V.last A.up.up)
    let q := h.up.up.up
    exact (agreeD (acts q s) (acts q t) j).iff (agreeD s t j)
  let c := (Num.norm (V.last A)).up.up.up
  let n := (Num.norm (V.last A.up)).up.up
  let m := (Num.norm (V.last A.up.up)).up
  let b := Num.norm (V.last A.up.up.up)
  exact z.imp ((p v).imp (D.exN (D.allN (D.exN (D.allN ((m.le b).imp
    ((motionSumD p x y l o e h.up.up.up.up b n v.up.up.up.up).le (weightedD c (weightedD b b)))))))))

end IU222FO.Decode
