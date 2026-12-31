import Directed.CarrierSampler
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

theorem accepted_positive (a : translated J P) (r : regular F)
    (d : dominated J F μ P B) (e : Region M E)
    (w : idealFull (joint J F P) E) : AE (fun R => Positive (accepted μ E R)) := by
  obtain ⟨C,q⟩ := r.2.2
  obtain ⟨Y,y⟩ := w
  apply ((a (join B (join C Y))).both (random_ae P)).mono
  rintro R ⟨⟨X,b,h⟩,z⟩
  have root : Root J P X R := ⟨z,h⟩
  have v := (join_r _ _).trans b
  obtain ⟨σ,_,p⟩ := (q _ ((join_l _ _).trans v)).1
  have g : Region M (fun t => E (join R t)) := fun t => e ((RV.const R).join t)
  have n := (p _ g).mp (y _ ((join_r _ _).trans v) R root)
  apply byContradiction
  intro l
  have k : Region M (fun t => ¬E (join R t)) := fun t => (g t).neg
  have t : law (μ R) (fun t => ¬E (join R t)) := by
    intro j
    have u : Thin (accepted μ E R) j := not_not.mp fun v => l ⟨j,v⟩
    exact u.sub fun _ w => not_not.mp w
  have f := (p _ k).mp (d _ ((join_l _ _).trans b) R root _ k t)
  obtain ⟨x,p,l⟩ := AE.exists_mem (AE.both n f)
  exact l p

theorem restricted_reverse (ad : AD M) (a : translated J P) (r : regular F)
    (s : Sampler μ) (d : dominated J F μ P B) (e : Region M E)
    (w : carrier (experiment μ) (idealFull (joint J F P)) E) :
    AC (law (experiment (clipLaw μ E))) (idealFull (joint J F P)) := by
  intro V v b
  have p : Region M (fun y => E y → V y) := fun y => (e y).imp (v y)
  have h := (experiment_iff ad s p).mp (w.2 _ v b)
  apply (experiment_iff ad (clipD s e) v).mpr
  apply ((accepted_positive a r d e w.1).both h).mono
  intro R q
  exact clip_full (E₁:=fun y => V (join R y)) ad s e q.1
    (fun y => v ((RV.const R).join y)) q.2

theorem joint_forward (ad : AD M) (t : High J P C)
    (s : Sampler μ) (d : dominated J F μ P B) :
    AC (idealFull (joint J F P)) (law (experiment μ)) := by
  intro E e h
  have v : Region M (fun R => law (μ R) (fun y => E (join R y))) := by
    intro Γ A x r
    apply aeD
    let z := r.up.up.up
    exact e (z.join (s z (RV.view (V.last _))))
  obtain ⟨Y,p⟩ := all_roots_avoid ad t v ((experiment_iff ad s e).mp h)
  refine ⟨join Y B,fun X b R l => d _ ((join_r _ _).trans b) R l _
    (fun y => e ((RV.const R).join y)) (p _ ((join_l _ _).trans b) R l)⟩

end Observation

end Directed
