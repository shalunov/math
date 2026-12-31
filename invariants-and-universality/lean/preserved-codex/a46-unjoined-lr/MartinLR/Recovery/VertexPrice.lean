import MartinLR.Recovery.VertexSum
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
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

def unitDepth (k : N M) := plus (plus k (ev k)) (depth k)

theorem units_vertex (k : N M) : stretch (pow k) (unitDepth k) = mass (depth k) := by
  have e : plus k (plus k (ev k)) = depth k := (add_assoc ..).symm
  rw [unitDepth,stretch_assoc,pow,←stretch_assoc 1 k _,e]
  rfl

def Heavy (H : N M → Real M → N M → Fn M) (y : Real M) (j m k : N M) :=
  Over (byHidden H y m k) k (plus (unitDepth k) j) 0

theorem heavyD (a : GridDef H) (y : RV A Y) (j : Num A I) (m : Num A J) (k : Num A K)
    (x : RV A X) : D A (fun z => Heavy H (Y z) (I z) (J z) (K z) (X z)) :=
  (powerD (((k.add (k.add k)).add (depthD k)).add j)).lt
    (stretchD (byHiddenD a y m k (addressD k x)) (Num.const _))

theorem heavy_price (a : Majorant H) (y : Real M) (j m : N M) :
    Later fun k => Thin (Heavy H y (S j) m k) j := by
  obtain ⟨u,h⟩ := vertex_mass a y m
  refine ⟨u,fun k e => ?_⟩
  apply fiber_bound (pile_in a.internal _ _ _) (bucket_in k)
  rw [zp,stretch_assoc,units_vertex,stretch_s]
  have t := stretch_mono j (h (depth k) (ll e (ll (leP ..) (leP ..))))
  rw [ev,stretch_add] at t
  exact t

theorem ever_heavy (ad : AD M) (a : Majorant H) (y : Real M) (j : N M) :
    Thin (Recurrent (Heavy H y (S (S j)))) j := by
  apply recurrent_price ad
    (fun m k x => heavyD a.internal (RV.const _) (Num.const _) m k x)
  · intro i j e k x u
    exact tll u (stretch_mono _ (byHidden_mono a.internal y k _ e))
  exact heavy_price a y (S j)

def FiniteSum (H : N M → Real M → N M → Fn M) (y h : Real M) :=
  ∃ j, ∀ m r, ∃ k, r ≤ k ∧ byHidden H y m k (address k h) ≤ pow (plus (unitDepth k) j)

theorem finite_sumD (a : GridDef H) (y : RV A Y) (x : RV A X) :
    D A (fun z => FiniteSum H (Y z) (X z)) := by
  apply D.exN
  apply D.allN
  apply D.allN
  apply D.exN
  let j := (Num.norm (V.last A)).up.up.up
  let m := (Num.norm (V.last A.up)).up.up
  let r := (Num.norm (V.last A.up.up)).up
  let k := Num.norm (V.last A.up.up.up)
  exact (r.le k).and ((byHiddenD a y.up.up.up.up m k (addressD k x.up.up.up.up)).le
    (powerD (((k.add (k.add k)).add (depthD k)).add j)))

theorem finite_sum_ae (ad : AD M) (a : Majorant H) (y : Real M) : AE (FiniteSum H y) := by
  intro j
  apply (ever_heavy ad a y j).sub
  intro x e
  apply Classical.byContradiction
  intro w
  apply e
  refine ⟨S (S j),fun m r => ?_⟩
  apply Classical.byContradiction
  intro v
  apply w
  refine ⟨m,r,fun k p => ?_⟩
  rw [Heavy,Over,stretch_zero]
  exact (total _ _).resolve_left (fun z => v ⟨k,p,z⟩)
end MartinLR.Recovery.Hidden
