import Directed.PanelCarrier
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

def limitSet (f : Fn M) (z : Real M) := ∃ i, ∀ n, i < n → panel (f n) z

theorem fitted (ad : AD M) (d : MapD σ) (u : Inside f)
    (p : ∀ i, fit σ D₀ (ev i) (f i)) (e : Region M E) (a : carrier σ D₀ E) :
    law σ (fun z => E z ↔ limitSet f z) := by
  let L₀ := fun i x => ¬(E (σ x) ↔ panel (f i) (σ x))
  have r : ChoiceDef M L₀ := fun i x => ((e (d x)).iff
    (panelD ((FnV.fixed u).call i) (d x))).neg
  have l (i) : Thin (L₀ i) (ev i) := fit_error e a (p i)
  intro k
  apply (Energy.past_budget ad r l k).sub
  intro x b
  apply byContradiction
  intro z
  have w (i) (y : k < i) : E (σ x) ↔ panel (f i) (σ x) := byContradiction fun h => z ⟨i,y,h⟩
  apply b
  constructor
  · exact fun h => ⟨k,fun n a => (w n a).mp h⟩
  rintro ⟨i,h⟩
  exact (w (S (plus i k)) (ltS.mpr (leQ _ _))).mpr (h _ (ltS.mpr (leP _ _)))

theorem carrier_limit (ad : AD M) (dc : DC M) (d : MapD σ)
    (h : classD D₀) (s : FilterLaw D₀) (v : AC D₀ (law σ)) (u : Inside f)
    (p : ∀ i, fit σ D₀ (ev i) (f i)) :
    carrier σ D₀ (limitSet f) := by
  obtain ⟨E,e,a⟩ := least_full ad dc d h s
  have q : Region M (limitSet f) := by
    intro Γ A _ x
    apply D.exN
    apply D.allN
    let n := Num.norm (V.last A.up)
    exact ((Num.norm (V.last A)).up.lt n).imp (panelD ((FnV.fixed u).call n) x.up.up)
  have l := fitted ad d u p e a
  exact ⟨(carrier_iff a e s v q).mpr (AE.mono l fun _ t => t.mp),
    fun _ b r => AE.mono (AE.both l (a.2 _ b r)) fun _ t z => t.2 (t.1.mpr z)⟩

end Observation

end Directed
