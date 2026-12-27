import IU222SwitchCell
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y Z F : Real M → Real M}

open Directions

def Lag (F : Real M → Real M) (b d : N M) :=
  ∀ j r s, Agree r s (baseAt b d j) → ∀ i, i < d →
    diffAt b d j i (F r) (F s) = diffAt b d j i r s

theorem carry_score (ad : AD M) (y : Symmetry x F) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (m : Lag F b d)
    (z : active k f n E F r) (v : Real M) (a j : N M) :
    let P := Domain k f n E
    let X := residual k
    let Y := observe k f (received G T)
    let Z := observe k f (nextObs G n E T F)
    digitScore P X Z b d a j (displaced b d j (X r) v) r =
      digitScore P X Y b d a j (displaced b d j (F (X r)) v) (turn k f G n F r) := by
  intro P X Y Z
  let u := displaced b d j (X r) v
  let w := candidate (X r) b d j u
  have q : Agree w (X r) (baseAt b d j) := candidate_head _ _ _ _ _
  have B : Level d u := ⟨_,rfl⟩
  have A : digitWord b d j w = displaced b d j (X r) v := candidate_digit _ _ _ B
  have e : digitWord b d j (F w) = displaced b d j (F (X r)) v :=
    diff_eq.mpr fun i p => (m j w (X r) q i p).trans (diff_eq.mp A i p)
  have H := branch_turn ad y o h l t b d j z w
  dsimp only at H
  unfold w at H
  rw [candidate_read _ _ _ _ _ B,BranchCut,cyl_eq ((y.levels _ _ _).mpr q),
    ← (turn_info y o h l z).2.1,e] at H
  exact congrArg (fun J => cutIndex J a) H

theorem one_price (ad : AD M) (y : Symmetry x F) (o : Obstruction x n G C E)
    (h : Chart k f) (l : n ≤ pow k) (t : Indices M T) (m : Lag F b d)
    (e : i < n) (u : Safe E r) (z : Safe E (F r)) (v : Real M) (a j : N M) :
    let P := Domain k f n E
    let X := residual k
    let Y := observe k f (received G T)
    let Z := observe k f (nextObs G n E T F)
    traceCost (traceAt k f G E n T b d r i v)
      (traceAt k f G E n T b d (F r) (mate G n r (F r) i) v) a j (tag 0) =
      scoreGap P X Y Z b d a j (displaced b d j r v) (install (f i) r) := by
  intro P X Y Z
  obtain ⟨p,q⟩ := chart_install h (tll e l) r
  have w : active k f n E F (install (f i) r) := by
    rw [active,Domain,p,q]
    exact ⟨⟨e,u⟩,z⟩
  have c := carry_score ad y o h l t m w v a j
  dsimp only [turn] at c
  rw [q,p] at c
  unfold scoreGap Z
  rw [c]
  rfl

end Switch
end IU222FO.Decode
