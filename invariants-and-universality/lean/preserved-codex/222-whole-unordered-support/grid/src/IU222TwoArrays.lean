import IU222PenaltyRanks
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


variable {W D₀ D₁ : N M → N M → Real M → N M}

def Bank (M : Model.{u}) (W : N M → N M → Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {z j : Γ → N M} {r : Γ → Real M},
    Num A z → Num A j → RV A r → Num A (fun t => W (z t) (j t) (r t))

theorem Bank.row (w : Bank M W) (z : N M) : Indices M (W z) :=
  fun j r => w (Num.const _) j r

theorem Bank.sum (w : Bank M W) : Bank M (fun z => tally (W z)) := by
  intro Γ A z i r v x y
  exact Num.iter (s:=fun t j k => plus k (W (z t) j (r t))) (Num.const _) x
    ((Num.norm (V.last A.up)).add (w v.up.up (Num.norm (V.last A)).up y.up.up))

def Capped (D₀ : N M → N M → Real M → N M) (c : N M) (r : Real M) :=
  ∀ m, ∃ i, ∀ z, i ≤ z → D₀ z m r ≤ weighted c (square z)

def CoBound (D₁ : N M → N M → Real M → N M) (r : Real M) :=
  ∃ q, ∀ m i, ∃ z, i ≤ z ∧ D₁ z m r < weighted q (cubeScale z)

def TooHigh (D₁ : N M → N M → Real M → N M) (q m i : N M) (r : Real M) :=
  ∀ z, i ≤ z → weighted q (cubeScale z) ≤ D₁ z m r

theorem cappedD (u : Bank M D₀) {c : Γ → N M} {r : Γ → Real M} (v : Num A c) (w : RV A r) :
    D A (fun t => Capped D₀ (c t) (r t)) := by
  let m := (Num.norm (V.last A)).up.up
  let i := (Num.norm (V.last A.up)).up
  let z := Num.norm (V.last A.up.up)
  exact D.allN (D.exN (D.allN ((i.le z).imp
    ((u z m w.up.up.up).le (weightedD v.up.up.up (weightedD z z))))))

theorem tooHighD (u : Bank M D₁) {q m i : Γ → N M} {r : Γ → Real M}
    (v : Num A q) (x : Num A m) (y : Num A i) (w : RV A r) :
    D A (fun t => TooHigh D₁ (q t) (m t) (i t) (r t)) := by
  let z := Num.norm (V.last A)
  exact D.allN ((y.up.le z).imp ((weightedD v.up (weightedD z (weightedD z z))).le
    (u z x.up w.up)))

theorem coBoundD (u : Bank M D₁) : Region M (CoBound D₁) := by
  intro Γ A r x
  let q := (Num.norm (V.last A)).up.up.up
  let m := (Num.norm (V.last A.up)).up.up
  let i := (Num.norm (V.last A.up.up)).up
  let z := Num.norm (V.last A.up.up.up)
  exact D.exN (D.allN (D.allN (D.exN ((i.le z).and
    ((u z m x.up.up.up.up).lt (weightedD q (weightedD z (weightedD z z))))))))

end Stopping
end IU222FO.Decode
