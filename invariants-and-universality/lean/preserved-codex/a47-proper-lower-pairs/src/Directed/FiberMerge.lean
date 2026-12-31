import Directed.FiberPlan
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

def pooled (M : Model) (I : M.obj) (R x : Real M) :=
  cellKernel (entry M I (index (fstTape x))) R (sndTape x)

theorem pooledD (M : Model) (I : M.obj) : Sampler (pooled M I) :=
  fun r x => lawD (entryD (V.const I) (indexD (fstD x))) (r.join (sndD x))

theorem pooled_full (ad : AD M) (d : Region M E) (v : law (experiment (pooled M I)) E)
    (i : N M) : law (experiment (cellKernel (entry M I i))) E := by
  apply (experiment_iff ad (cellSampler _) d).mpr
  apply ((experiment_iff ad (pooledD M I) d).mp v).mono
  intro R w
  have t : Region M (fun x => E (join R (pooled M I R x))) :=
    fun x => d ((RV.const _).join (pooledD _ _ (RV.const _) x))
  obtain ⟨x,l,r⟩ := index_hit (fubini_out false ad t w) i
  change AE (fun y => E (join R (pooled M I R (join x y)))) at r
  simpa only [law,pooled,fst_join,snd_join,l] using r

theorem pooled_dominates (ad : AD M) (s : MapD σ)
    (m : ∀ E, Region M E → AE E → law (rootMap σ) E) :
    ∃ μ, Sampler μ ∧ AC (law σ) (law (experiment μ)) := by
  have r : MapD (rootMap σ) := fun x => fstD (s x)
  obtain ⟨f,h,q⟩ := patched ad r
  obtain ⟨I,b⟩ := real_choice ad (coversPatchD s h) (patch_plan ad s m h)
  refine ⟨_,pooledD M I,fun E d e => ?_⟩
  obtain ⟨G,_,z⟩ := normalized d
  let L := fun k x => patch f k x = rootMap σ x → E (σ x)
  have t : ChoiceDef M L := fun k x =>
    (Path.eqD (patchD h k x) (r x)).imp (d (s x))
  have v (k) : AE (L k) := by
    have a := b k G (by rw [z];exact pooled_full ad d e k)
    rwa [z] at a
  apply (q.both (all_fair ad t v)).mono
  rintro x ⟨⟨k,g⟩,w⟩
  exact w k g

theorem conditional_forward (ad : AD M) (s : MapD σ)
    (m : ∀ E, Region M E → AE E → law (rootMap σ) E) :
    ∃ μ, BorelSampler μ ∧ AC (law σ) (law (experiment μ)) := by
  obtain ⟨μ,v,a⟩ := pooled_dominates ad s m
  obtain ⟨ν,b,t⟩ := version_sampler ad v
  refine ⟨ν,b,fun E d e => a E d ?_⟩
  apply (experiment_iff ad v d).mpr
  apply (t.both ((experiment_iff ad b.1 d).mp e)).mono
  rintro R ⟨p,u⟩
  apply (p.both u).mono
  rintro y ⟨j,c⟩
  rwa [j]

end Game

end Observation

end Directed
