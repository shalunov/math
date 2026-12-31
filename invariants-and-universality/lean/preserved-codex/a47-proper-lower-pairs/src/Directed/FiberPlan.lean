import Directed.FiberPatches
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

def rootMap (σ : Real M → Real M) (x : Real M) := fstTape (σ x)
def cellKernel (U R Y : Real M) := decodeLaw U (join R Y)

def coversPatch (σ : Real M → Real M) (f : Fn M) (k : N M) (U : Real M) :=
  ∀ I, law (experiment (cellKernel U)) (event M I) →
    AE (fun x => patch f k x = rootMap σ x → event M I (σ x))

theorem coversPatchD (s : MapD σ) (h : Inside f) : ChoiceDef M (coversPatch σ f) := by
  intro Γ A _ _ i u
  apply D.all
  let I := (V.last A).up.up.up
  let x := RV.view (V.last A.up.up.up)
  apply D.imp
  · apply aeD
    exact ((fstD x).join (lawD u.up.up.up.up ((fstD x).join (sndD x)))).v.mem I
  apply aeD
  exact (Path.eqD (patchD h i.up.up.up.up x) (fstD (s x))).imp ((s x).v.mem I)

theorem cellSampler (U : Real M) : Sampler (cellKernel U) :=
  fun r y => lawD (RV.const U) (r.join y)

theorem patch_plan (ad : AD M) (s : MapD σ)
    (m : ∀ E, Region M E → AE E → law (rootMap σ) E) (h : Inside f) (k : N M) :
    ∃ U, coversPatch σ f k U := by
  have a := patch_frame h k
  obtain ⟨g,d,b⟩ := certificate ad a
  let H := fun R y => sndTape (σ (decodeLaw (g R) y))
  have z : Sampler H := fun r y => sndD (s (lawD (d r) y))
  obtain ⟨μ,⟨_,U,u⟩,q⟩ := version_sampler ad z
  refine ⟨U,fun I v => ?_⟩
  let L := fun R x => event M I (join R (sndTape (σ x)))
  have l : BiRegion M L := fun r x => (r.join (sndD (s x))).v.mem (V.const _)
  let Z := fun R => certified (patch f k) (scopeAt f k) R (g R) ∧
    law (decodeLaw (g R)) (L R)
  have r : Region M Z := by
    intro Γ A _ x
    apply (certifiedD a x (d x)).and
    apply aeD
    exact l x.up.up.up (lawD (d x.up.up.up) (RV.view (V.last _)))
  have e : AE Z := by
    apply (b.both (q.both ((experiment_iff ad (cellSampler U) (eventD M I)).mp v))).mono
    rintro R ⟨c,w,t⟩
    refine ⟨c,?_⟩
    apply (w.both t).mono
    rintro y ⟨i,j⟩
    have y₀ : H R y = cellKernel U R y := i.trans (reads_unique (u R y) (reads_total _ _).choose_spec)
    change event M I (join R (H R y))
    rwa [y₀]
  apply (AE.both (m Z r e) (joint_pull ad a d l)).mono
  rintro x ⟨p,w⟩ t
  rw [t] at w
  have y := w p.1 p.2
  change event M I (join (fstTape (σ x)) (sndTape (σ x))) at y
  obtain ⟨r',s',j⟩ := join_surj (σ x)
  rwa [j,fst_join,snd_join,← j] at y

end Game

end Observation

end Directed
