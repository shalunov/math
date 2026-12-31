import Directed.ConditionalLaw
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

/-- One internal relation between degrees and the sets of reals which
are full in the corresponding observation measure class. -/
def graphOfClasses (H : M.obj) (F : Obs M) :=
  ∀ X I, M.mem I (events M) → (M.atPair H (degree X) I ↔ F X (event M I))

theorem class_graph (d : Coded F) (u : ∀ X Y, degree X = degree Y → Same (F X) (F Y)) :
    ∃ H, graphOfClasses H F := by
  let L₀ := fun z => ∃ X : Real M, ∃ I, z = M.ordered (degree X) I ∧ F X (event M I)
  have l : D (base M) L₀ := by
    apply D.exR
    apply D.ex
    let x := (RV.view (V.last (base M))).up
    let a := V.last (base M).up
    exact ((V.root M).up.up.eq ((V.degree x).ord a)).and (d x a)
  obtain ⟨H,p⟩ := sep (M.power (M.power (events M))) l
  refine ⟨H,fun X I v => ?_⟩
  rw [Sets.atPair,p]
  constructor
  · rintro ⟨_,Y,K,e,w⟩
    obtain ⟨b,rfl⟩ := op_inj (M:=M) e
    exact (u X Y b _ (eventD M _)).mpr w
  intro a
  have r : M.mem (degree X) (events M) := by
    apply (M.power_spec _ _).mpr
    intro t b
    obtain ⟨Y,rfl,_⟩ := (degree_spec X t).mp b
    exact (M.power_spec _ _).mpr Y.sub
  exact ⟨pair_bound r v,X,I,rfl,a⟩

theorem graph_coded (d : graphOfClasses H F) : Coded F := by
  intro Γ A x v a e
  have q : D A (fun z => ∃ I, M.mem I (events M) ∧ M.atPair H (degree (x z)) I ∧
      ∀ y, event M I y ↔ event M (v z) y) := by
    apply D.ex
    let b := V.last A
    apply (b.mem (V.const _)).and
    apply (((V.degree a.up).ord b).mem (V.const _)).and
    apply allR
    let y := RV.view (V.last A.up)
    exact (y.v.mem b.up).iff (y.v.mem e.up.up)
  apply q.congr
  intro z
  constructor
  · rintro ⟨I,h,w,u⟩
    rw [←show event M I = event M (v z) from funext fun y => propext (u y)]
    exact (d _ _ h).mp w
  intro w
  obtain ⟨I,h,t⟩ := normalized (eventD M (v z))
  exact ⟨I,h,(d _ _ h).mpr (by rwa [t]),fun y => by rw [t]⟩

theorem class_graph_iff :
    (Coded F ∧ ∀ X Y, degree X = degree Y → Same (F X) (F Y)) ↔
      ∃ H, graphOfClasses H F := by
  constructor
  · exact fun ⟨d,u⟩ => class_graph d u
  rintro ⟨H,d⟩
  refine ⟨graph_coded d,fun X Y q E e => ?_⟩
  obtain ⟨I,h,rfl⟩ := normalized e
  rw [←d _ _ h,←d _ _ h,q]

theorem probability_borel (ad : AD M) :
    probability D₀ ↔ ∃ C σ, MapD σ ∧ (∀ x, Reads C x (σ x)) ∧ Same D₀ (law σ) := by
  constructor
  · rintro ⟨σ,m,e⟩
    obtain ⟨C,τ,k,w,t⟩ := version ad m
    exact ⟨C,τ,k,w,e.trans (law_eq t)⟩
  exact fun ⟨_,σ,d,_,e⟩ => ⟨σ,d,e⟩

end Observation

end Directed
