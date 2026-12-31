import Directed.AllTests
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

def experiment (μ : Real M → Real M → Real M) (t : Real M) :=
  join (fstTape t) (μ (fstTape t) (sndTape t))

theorem experimentD (s : Sampler μ) : MapD (experiment μ) :=
  fun t => (fstD t).join (s (fstD t) (sndD t))

theorem experiment_iff (ad : AD M) (s : Sampler μ) (e : Region M E) :
    law (experiment μ) E ↔ AE (fun R => law (μ R) (fun z => E (join R z))) := by
  have d : Region M (fun t => E (experiment μ t)) := fun t => e (experimentD s t)
  unfold law
  rw [fubini false ad d]
  change AE (fun x => AE (fun y => E (experiment μ (join x y)))) ↔ _
  simp only [experiment,fst_join,snd_join]

theorem reverse_joint (ad : AD M) (s : Sampler μ)
    (u : AC (law (experiment μ)) (idealFull (joint J F P))) : represented J F μ P := by
  intro L d e
  let E₀ := fun z => L (fstTape z) (sndTape z)
  have p : Region M E₀ := fun x => d (fstD x) (sndD x)
  have q : idealFull (joint J F P) E₀ := by
    unfold idealFull joint E₀
    simpa only [fst_join,snd_join] using e
  have l := (experiment_iff ad s p).mp (u _ p q)
  simpa only [E₀,fst_join,snd_join] using l

theorem marginal_of_joint (ad : AD M) (h : High J P C) (a : translated J P)
    (u : regular F) (d : Region M E)
    (p : Same (idealFull (joint J F P)) (law σ)) :
    law (fun t => fstTape (σ t)) E ↔ AE E :=
  (p (fun z => E (fstTape z)) (fun x => d (fstD x))).symm.trans (marginal_fair ad h a u d)

theorem joint_protection (ad : AD M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (z : regular F)
    (u : MapD σ) (q : AC (idealFull (joint J F P)) (law σ)) :
    OnCone (fun X => ∀ R, Root J P X R →
      F X (fun v => protectedAt X σ (join R v))) :=
  protection_all ad u q (joint_regular ad g h t z)

def visible (J : Real M → M.obj) (F : Obs M) (X : Real M) :=
  ∀ Y, J X = degree Y → AC (F X) (outputLaw (join X Y))

/-- Every actual root supports the same simultaneous assertion.
The marginal, protection and visibility clauses have distinct roles. -/
theorem conditional_parts (ad : AD M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (z : regular F) (v : OnCone (visible J F))
    (s : Sampler μ) (q : Same (idealFull (joint J F P)) (law (experiment μ))) :
    represented J F μ P ∧ OnCone (fun X => ∀ R, Root J P X R →
      Edge.Weak X R ∧ AC (F X) (outputLaw (join X (join P R))) ∧
      F X (fun v => protectedAt X (experiment μ) (join R v))) := by
  obtain ⟨B,b⟩ := joint_protection ad g h t z (experimentD s) (fun _ e => (q _ e).mpr)
  obtain ⟨Y,y⟩ := v
  refine ⟨reverse_joint ad s (fun _ e => (q _ e).mp),join C (join B Y),fun X x R r => ?_⟩
  have w := (join_r _ _).trans x
  exact ⟨Edge.actual_weak ad t ((join_l _ _).trans x) r,
    y _ ((join_r _ _).trans w) _ r.2,b _ ((join_l _ _).trans w) R r⟩

end Observation

end Directed
