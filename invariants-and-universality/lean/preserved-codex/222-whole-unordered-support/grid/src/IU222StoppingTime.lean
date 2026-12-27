import IU222PenaltyCharge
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


def past (P : Real M → Prop) (X Y : Real M → Real M) (o d : N M)
    (B : N M → Real M → N M) :=
  ∀ i, Known P X Y (baseAt o d i) (B i)

def spent (X : Real M → Real M) (o d a : N M) (B : N M → Real M → N M) (j : N M) :=
  off (Digit X o d j a) (B j)

def halt (X : Real M → Real M) (o d a c : N M) (B : N M → Real M → N M)
    (j : N M) (r : Real M) :=
  if tally (spent X o d a B) j r ≤ c then B j r else 0

theorem spentD (x : SignalD M X) (o d a : N M) (u : Indices M B) : Indices M (spent X o d a B) :=
  fun i r => Num.cond (digitDef x (Num.const _) (Num.const _) i (Num.const _) r)
    (Num.const _) (u i r)

theorem haltD (x : SignalD M X) (o d a c : N M) (u : Indices M B) :
    Indices M (halt X o d a c B) :=
  fun i r => Num.cond ((tallyD (spentD x o d a u) i r).le (Num.const _)) (u i r) (Num.const _)

theorem halt_le (X : Real M → Real M) (o d a c : N M) (B : N M → Real M → N M)
    (j : N M) (r : Real M) : halt X o d a c B j r ≤ B j r := by
  unfold halt; split
  · exact refl _
  exact zle _

theorem tally_known (v : Indices M R) (h : ∀ j, j < i → R j r = R j s) :
    tally R i r = tally R i s := by
  refine D.ind (r:=fun j => j ≤ i → tally R j r = tally R j s) ?_ ?_ ?_ i (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((tallyD v j (RV.const _)).eq (tallyD v j (RV.const _)))
  · intro _; rw [tally_zero v,tally_zero v]
  intro j p w
  rw [tally_s v,tally_s v,p (.inr (Sle.mp w)),h j (Sle.mp w)]

theorem halt_past (x : SignalD M X) (a c : N M) (u : Indices M B) (h : past P X Y o d B) :
    past P X Y o d (halt X o d a c B) := by
  intro i r s v w q t
  have J : tally (spent X o d a B) i r = tally (spent X o d a B) i s := by
    apply tally_known (spentD x o d a u)
    intro j e
    have E := base_mono o d (Sle.mpr e)
    rw [base_s] at E
    have m : digitWord o d j (X r) = digitWord o d j (X s) := by
      apply cyl_eq
      intro p l
      rw [letters_bit,letters_bit,site,t _ (tll (strictR _ l) E)]
    unfold spent off Digit
    rw [m,h j r s v w q (fun p z => t _ (tll z (base_mono _ _ (.inr e))))]
  unfold halt
  rw [J,h i r s v w q t]

end Stopping
end IU222FO.Decode
