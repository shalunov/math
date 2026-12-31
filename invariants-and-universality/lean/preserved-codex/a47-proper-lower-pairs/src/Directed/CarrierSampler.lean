import Directed.LotteryReceiver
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

def accepted (μ : Real M → Real M → Real M) (E : Real M → Prop) (R x : Real M) :=
  E (join R (μ R x))

/-- Retain every sample already in the joint carrier and redirect only
the rejected draws. No measurable choice of new laws by degree. -/
def clipLaw (μ : Real M → Real M → Real M) (E : Real M → Prop) (R x : Real M) :=
  if accepted μ E R x then μ R x else μ R (route (accepted μ E R) x)

theorem acceptedD (s : Sampler μ) (e : Region M E) : BiRegion M (accepted μ E) :=
  fun x y => e (x.join (s x y))

theorem clipD (s : Sampler μ) (e : Region M E) : Sampler (clipLaw μ E) := by
  intro Γ A x y a b
  apply branchD (acceptedD s e a b) (s a b)
  apply s a
  exact toggleD b (sampleD (minD
    (P:=fun z i => accepted μ E (x z) (toggle (y z) (IU8114.sample i)))
    (acceptedD s e a.up (toggleD b.up (sampleD (Num.norm (V.last A)))))))

theorem clip_full (ad : AD M) (s : Sampler μ) (e : Region M E)
    (v : Positive (accepted μ E R)) (d : Region M E₁)
    (h : AE (fun x => accepted μ E R x → E₁ (μ R x))) :
    law (clipLaw μ E R) E₁ := by
  have a : Region M (accepted μ E R) := fun x => acceptedD s e (RV.const R) x
  have u : Region M (fun x => accepted μ E R x → E₁ (μ R x)) :=
    fun x => (a x).imp (d (s (RV.const _) x))
  apply (h.both ((route_hits ad a v).both (route_pull ad u h (accepted μ E R)))).mono
  rintro x ⟨w,q,t⟩
  unfold clipLaw
  split
  · exact w (by assumption)
  exact t q

theorem clip_dominated (ad : AD M) (e : Region M E)
    (q : probability D₀) (u : AC D₀ (law (μ R))) (t : D₀ (fun y => E (join R y))) :
    AC D₀ (law (clipLaw μ E R)) := by
  intro B b v
  have d : Region M (fun y => E (join R y)) := fun y => e ((RV.const _).join y)
  have p : Region M (fun y => E (join R y) → B y) := fun y => (d y).imp (b y)
  have a : D₀ (fun y => E (join R y) → B y) := by
    apply u _ p
    apply AE.mono v
    intro x g h
    rwa [clipLaw,ite_eq_left (show accepted μ E R x from h)] at g
  have f := q.filter ad
  exact f.upward _ _ (fun y => (d y).and (p y)) b
    (f.inter _ _ d p t a) (fun _ w => w.2 w.1)

end Observation

end Directed
