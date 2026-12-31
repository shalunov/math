import Directed.PauseSecond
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

theorem count_full (dc : DC M) (d : FilterLaw D₀) (v : ChoiceDef M L)
    (h : ∀ i, D₀ (L i)) : D₀ (fun y => ∀ i, L i y) := by
  let Z := fun i I => ∀ x, event M I x ↔ L i x
  have r : ObjFamily M Z := by
    intro Γ A _ _ i g
    apply allR
    let y := RV.view (V.last A)
    exact (y.v.mem g.up).iff (v i.up y)
  have t (i) : ∃ I, M.mem I (events M) ∧ Z i I := by
    obtain ⟨I,u,e⟩ := normalized (E:=L i) (fun x => v (Num.const i) x)
    exact ⟨I,u,fun x => by rw [e]⟩
  obtain ⟨G,b⟩ := select_objects dc r t
  have w (i) : D₀ (event M (terms M G i)) := by
    rw [show event M (terms M G i) = L i from funext fun y => propext ((b i).2 y)]
    exact h i
  have y : Region M (fun y => ∀ i, L i y) := by
    intro Γ A _ y
    apply D.allN
    exact v (Num.norm (V.last A)) y.up
  exact d.upward _ _ (intersectionR _ _) y (d.count G w)
    (fun x f i => ((b i).2 x).mp (f i))

theorem no_slow (ad : AD M) (dc : DC M) (a : classD D₀) (d : FilterLaw D₀) (t : tested D₀) :
    ¬slow D₀ := by
  rintro ⟨H,p,b⟩
  obtain ⟨g,h,u⟩ := bounded_expiry ad a d t H
  have r : ChoiceDef M (fun i => OpenAt (entry M H i) 0) :=
    fun i y => openD (entryD (V.const _) i) (Num.const _) y
  have q : Region M (fun y => ∀ i, OpenAt (entry M H i) 0 y) := by
    intro Γ A _ y
    apply D.allN
    exact r (Num.norm (V.last A)) y.up
  have e : Region M (fun y => ∃ k, ∀ i, k < i → short H g i y) := by
    intro Γ A _ y
    apply D.exN
    apply D.allN
    let i := Num.norm (V.last A.up)
    exact ((Num.norm (V.last A)).up.lt i).imp (shortD h H i y.up.up)
  apply b g h
  apply d.upward _ _ (fun y => (q y).and (lateBoundR H h y)) e
    (d.inter _ _ q (lateBoundR H h) (count_full dc d r p) u)
  rintro y ⟨v,⟨k,l⟩⟩
  exact ⟨k,fun i m => on_time (v i) (l i m)⟩

theorem measures_parts (ad : AD M) (dc : DC M) (a : classD D₀)
    (d : FilterLaw D₀) (t : tested D₀) : measuresEveryPart D₀ := by
  apply (concentrated ad dc a d t).resolve_right
  apply not_or.mpr
  refine ⟨no_dual_failure ad,?_⟩
  rintro ⟨B,v,_,w⟩
  exact no_slow ad dc (restrict_coded a v) (restrict_filter dc d v) (restrict_tested t v) w

theorem field_parts (ad : AD M) (dc : DC M) (r : regular F) :
    measuresEveryPart (idealFull F) :=
  measures_parts ad dc (ideal_coded r.1) (ideal_filter ad r) (fun _ => test_condition ad r)

theorem joint_parts (ad : AD M) (dc : DC M) (g : DegreeMap J)
    (h : imageLaw J P) (t : High J P C) (r : regular F) :
    measuresEveryPart (idealFull (joint J F P)) :=
  field_parts ad dc (joint_regular ad g h t r)

end Game

end Observation

end Directed
