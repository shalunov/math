import Directed.PauseReceiver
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

def decodeLaw (C X : Real M) := (reads_total C X).choose

theorem lawD (u : RV A x) (v : RV A y) :
    RV A (fun z => decodeLaw (x z) (y z)) := by
  apply IU823FO.V.spec (r:=fun z w => ∃ t, w = Real.v t ∧ Reads (x z) (y z) t)
  · apply D.exR
    let t := RV.view (V.last A.up)
    exact ((V.last A).up.eq t.v).and (readsD u.up.up v.up.up t)
  intro z w
  constructor
  · rintro ⟨t,rfl,e⟩
    rw [reads_unique e (reads_total _ _).choose_spec]
    rfl
  rintro rfl
  exact ⟨_,rfl,(reads_total _ _).choose_spec⟩

def responseLaw (f : Fn M) (j : N M) (C : Real M) :=
  ∀ t, Thin (fun x => ¬Shift.panel t (decodeLaw C x)) (S (S (S (S (lo j))))) →
    force f (lo j) (hi j) t

theorem responseD (h : Inside f) : ChoiceDef M (responseLaw f) := by
  intro Γ A i x u c
  apply D.allN
  let t := Num.norm (V.last A)
  apply D.imp _ (forceD h u.lo.up u.hi.up t)
  apply coverD u.lo.up.s.s.s.s
  exact (panelD t.up.up (lawD c.up.up.up (RV.view (V.last _)))).neg

theorem response_rows (ad : AD M) (h : Inside f) :
    ∃ I, ∀ j, responseLaw f j (entry M I j) := by
  apply real_choice ad (responseD h)
  intro j
  obtain ⟨σ,d,w⟩ := obstruction h (lo j) (hi j) (no_dual_failure ad)
  obtain ⟨C,τ,_,p,b⟩ := version ad d
  refine ⟨C,fun t a => w t ?_⟩
  apply (a.either (b _)).sub
  intro x u
  apply or_iff_not_imp_right.mpr
  intro y
  have e : σ x = decodeLaw C x :=
    (not_not.mp y).trans (reads_unique (p x) (reads_total C x).choose_spec)
  rwa [← e]

end Game

end Observation

end Directed
