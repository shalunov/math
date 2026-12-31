import Directed.DetectionMaximum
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
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}
variable {ρ : Real M → Real M → Prop}

/-- Finite writing and agreement on the visible output. -/
structure Probe (X : Real M) (ρ : Real M → Real M → Prop)
    (T₀ : N M → N M → Real M → Prop) : Prop where
  code : Stages X T₀
  graph : BiRegion M ρ
  unique : ∀ v x y, ρ v x → ρ v y → x = y
  write : ∀ v z, ρ v z → ∀ i w, Shift.panel w z → ∃ t, T₀ (cp i w) t v
  limit : ∀ v f, frequent T₀ f v → ∃ z, ρ v z ∧ ¬rejects (fun i => lo (f i)) z

def probeReads (ρ : Real M → Real M → Prop) (U : Real M) (t : N M) (v : Real M) :=
  ∃ z, ρ v z ∧ stage U 0 t z

theorem probeReadsD (d : BiRegion M ρ) (U : Real M) : ChoiceDef M (probeReads ρ U) := by
  intro Γ A _ _ t x
  apply IU823FO.D.exR
  let y := RV.view (IU823FO.V.last A)
  exact (d x.up y).and (stageD (RV.const _) (Num.const _) t.up y)

theorem probe_open (ad : AD M) (d : BiRegion M ρ) (r : Region M E)
    (u : ∀ V, E V → ∃ Z, ρ V Z ∧ OpenAt U 0 Z) (k : N M) :
    ∃ t, Thin (lessPart E (probeReads ρ U t)) k := by
  let L₀ t V := E V → probeReads ρ U t V
  have h : ChoiceDef M L₀ := fun i v => (r v).imp (probeReadsD d U i v)
  have b : nested L₀ := by
    intro i j e y a c
    obtain ⟨z,p,s⟩ := a c
    exact ⟨z,p,stage_mono e _ s⟩
  have g (V) : ∃ t, L₀ t V := by
    by_cases v : E V
    · obtain ⟨Z,p,s⟩ := u V v
      obtain ⟨t,a⟩ := (IU821FO.covered _ _ _).mp s
      exact ⟨t,fun _ => ⟨Z,p,a⟩⟩
    exact ⟨0,fun z => (v z).elim⟩
  obtain ⟨t,q⟩ := eventual_all ad h b g k
  exact ⟨t,q.sub fun _ x y => x.2 (y x.1)⟩

theorem probe_budget (ad : AD M) (d : Probe X ρ T₀) (r : Region M E) (s : MapD σ)
    (v : law σ E₁) (u : ∀ V, E V → ∃ Z, ρ V Z ∧ ¬E₁ Z) (k i : N M) :
    ∃ w, feeOK σ i (lo w) ∧ Thin (lessPart E (feeHit T₀ i w)) k := by
  obtain ⟨U,a,b⟩ := full_compact ad s v (ev (S i))
  obtain ⟨n,t⟩ := probe_open (U:=U) ad d.graph r
    (fun V h => (u V h).imp fun Z p => ⟨p.1,not_not.mp (fun g => p.2 (a Z g))⟩) (S k)
  obtain ⟨w,c⟩ := encode (stageR U 0 n) (stageL _ _ _)
  let L₀ j V := probeReads ρ U n V → T₀ (cp i w) j V
  have p : ChoiceDef M L₀ := fun j y =>
    (probeReadsD d.graph U (Num.const n) y).imp
      (CohenInternal.stageVarD d.code (Num.const _) j y)
  have h (V) : ∃ j, L₀ j V := by
    by_cases l : probeReads ρ U n V
    · obtain ⟨Z,g,e⟩ := l
      obtain ⟨m,q⟩ := d.write V Z g i w ((c Z).mpr e)
      exact ⟨m,fun _ => q⟩
    exact ⟨0,fun e => (l e).elim⟩
  obtain ⟨j,q⟩ := eventual_all ad p (fun e V z h => d.code.grow _ _ _ e _ (z h)) h (S k)
  refine ⟨cp w j,?_⟩
  simp only [feeHit,lo_cp,hi_cp]
  refine ⟨b.sub fun _ y => stage_open _ ((c _).mp y),(t.either q).sub ?_⟩
  exact fun _ y => or_iff_not_imp_right.mpr fun z => ⟨y.1,fun a => y.2 ((not_not.mp z) a)⟩

end Game

end Observation

end Directed
