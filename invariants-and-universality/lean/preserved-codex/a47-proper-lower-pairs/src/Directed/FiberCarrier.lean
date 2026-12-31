import Directed.FiberMerge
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

theorem accepted_marginal (ad : AD M) (s : Sampler μ) (e : Region M E)
    (d : FilterLaw D₀) (a : AC D₀ (law (experiment μ))) (t : D₀ E)
    (m : ∀ L, Region M L → D₀ (fun z => L (fstTape z)) → AE L) :
    AE (fun R => Positive (accepted μ E R)) := by
  let L := fun R => Positive (accepted μ E R)
  have l : Region M L := by
    intro Γ A _ x
    apply D.exN
    apply D.neg
    apply coverD (Num.norm (V.last A))
    exact acceptedD s e x.up.up.up (RV.view (V.last _))
  let G := fun z => L (fstTape z)
  have g : Region M G := fun z => l (fstD z)
  have b : Region M (fun z => E z → G z) := fun z => (e z).imp (g z)
  have j : D₀ (fun z => E z → G z) := by
    apply a _ b
    apply (experiment_iff ad s b).mpr
    apply certain
    intro R k
    by_cases y : L R
    · apply ((certain (M:=M) (F:=fun _ => True) (fun _ => trivial)) k).sub
      intro x w _
      exact w (fun _ => by simpa only [G,fst_join] using y)
    have p : Thin (accepted μ E R) k := not_not.mp fun r => y ⟨k,r⟩
    exact p.sub fun _ w => (not_imp.mp w).1
  exact m L l (d.upward _ _ (fun z => (e z).and (b z)) g (d.inter _ _ e b t j)
    (fun _ h => h.2 h.1))

theorem exact_by_clip (ad : AD M) (dc : DC M) (r : classD D₀) (d : FilterLaw D₀)
    (s : Sampler μ) (a : AC D₀ (law (experiment μ)))
    (m : ∀ L, Region M L → D₀ (fun z => L (fstTape z)) → AE L) :
    ∃ ν, Sampler ν ∧ Same D₀ (law (experiment ν)) := by
  obtain ⟨E,e,c⟩ := least_full ad dc (experimentD s) r d
  have t := accepted_marginal ad s e d a c.1 m
  refine ⟨_,clipD s e,fun B b => ?_⟩
  have p : Region M (fun z => E z → B z) := fun z => (e z).imp (b z)
  constructor
  · intro u
    have w := (experiment_iff ad s p).mp (c.2 B b u)
    apply (experiment_iff ad (clipD s e) b).mpr
    apply (t.both w).mono
    intro R v
    exact clip_full (E₁:=fun y => B (join R y)) ad s e v.1
      (fun y => b ((RV.const R).join y)) v.2
  intro u
  have j : D₀ (fun z => E z → B z) := by
    apply a _ p
    apply (experiment_iff ad s p).mpr
    apply ((experiment_iff ad (clipD s e) b).mp u).mono
    intro R q
    apply AE.mono q
    intro y v g
    rwa [clipLaw,ite_eq_left (show accepted μ E R y from g)] at v
  exact d.upward _ _ (fun z => (e z).and (p z)) b
    (d.inter _ _ e p c.1 j) (fun _ y => y.2 y.1)

end Game

end Observation

end Directed
