import Directed.FiberExact
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def discounted (σ : Real M → Real M) (f : Fn M) (R : Real M) (t n j : N M) :=
  pow n * size (meet (bandAt σ R j) (fun x => ¬Shift.panel t x)) (f j) ≤
    size (bandAt σ R j) (f j)

def certified (σ : Real M → Real M) (f : Fn M) (R W : Real M) :=
  (∃ X, σ X = R) →
    law (decodeLaw W) (fun y => σ y = R) ∧
    ∀ t n, Thin (fun x => ¬Shift.panel t (decodeLaw W x)) (S (S n)) →
      ∀ b, ∃ j, b ≤ j ∧ discounted σ f R t n j

theorem discountedD (h : Frame σ f) (u : RV A x) (t : Num A p) (n : Num A q)
    (j : Num A r) : D A (fun z => discounted σ f (x z) (p z) (q z) (r z)) := by
  let k := (FnV.fixed h.level).call j
  let X := RV.view (V.last A.up)
  have v := h.bandD u.up.up j.up.up X
  exact (timesD (stretchD (Num.const 1) n)
    (Predictor.measureD (P:=fun z => meet (bandAt σ (x z) (r z)) (fun y => ¬Shift.panel (p z) y))
      k (v.and (panelD t.up.up X).neg))).le
    (Predictor.measureD (P:=fun z => bandAt σ (x z) (r z)) k v)

theorem certifiedD (h : Frame σ f) : BiRegion M (certified σ f) := by
  intro Γ A _ _ u v
  apply D.imp
  · apply D.exR
    exact Path.eqD (h.map (RV.view (V.last _))) u.up
  apply D.and
  · apply aeD
    exact Path.eqD (h.map (lawD v.up.up.up (RV.view (V.last _)))) u.up.up.up
  apply D.allN
  apply D.allN
  let t := (Num.norm (V.last A)).up
  let n := Num.norm (V.last A.up)
  apply D.imp
  · apply coverD n.s.s
    exact (panelD t.up.up (lawD v.up.up.up.up (RV.view (V.last _)))).neg
  apply D.allN
  apply D.exN
  let j := Num.norm (V.last A.up.up.up)
  exact ((Num.norm (V.last A.up.up)).up.le j).and
    (discountedD h u.up.up.up.up t.up.up n.up.up j)

theorem certificate (ad : AD M) (h : Frame σ f) :
    ∃ g, MapD g ∧ AE (fun R => certified σ f R (g R)) := by
  have v (R) : ∃ W, certified σ f R W := by
    by_cases b : ∃ X, σ X = R
    · obtain ⟨X,rfl⟩ := b
      have a : ChoiceDef M (bandAt σ (σ X)) := fun j x => h.bandD (RV.const _) j x
      obtain ⟨W,w⟩ := shadows_exist ad h.level a h.up
      exact ⟨W,fun _ => ⟨shadows_equal ad h X w,
        fun _ _ r => shadows_price a (h.bandL _) h.up (h.band_pos X) w r⟩⟩
    exact ⟨R,fun t => (b t).elim⟩
  obtain ⟨g,_,m,_,r⟩ := Labels.coded_relation ad (certifiedD h) (certain v)
  exact ⟨g,fun x => m.graph x,r⟩

end Game

end Observation

end Directed
