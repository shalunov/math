import IU13BNativePlayRoster
import IU13BNativeDemandFusion

set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.RealRun.Native
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.Views IU13B1.Views.Native IU13B1.Projection IU13B1.Towers IU13B1.Large

variable {M : ZFCModel.{0}}
variable {B κ δ μ T D P η Pairs Plays Boards Events Lengths Layouts Q : M.obj}

private theorem bank_retract_on_plays (bank : output M M.omegaTwo M.omegaOne M.omega B)
    (cover : ∀ u, real M u → ∃ a, M.mem a M.omegaTwo ∧ Occurs M B a u)
    (ord : M.Ordinal κ) (lo : M.mem M.omegaTwo δ) (hi : M.mem δ κ)
    (p : M.Product (M.power M.omega) (M.power M.omega) Pairs)
    (q : M.Product Pairs Pairs Plays) :
    ∃ code roster, M.mem M.omegaTwo κ ∧
      M.Map code Plays M.omegaTwo ∧ M.Map roster M.omegaTwo Plays ∧
      ∀ u, M.mem u Plays → M.app roster (M.app code u) = u := by
  obtain ⟨A,C,code,roster,pa,pc,small,cm,_,rm,_,ret⟩ := actual_four_play_roster bank cover ord lo hi
  have ep : A = Pairs := M.laws.ext _ _ (fun u => (pa u).trans (p u).symm)
  subst A
  have ec : C = Plays := M.laws.ext _ _ (fun u => (pc u).trans (q u).symm)
  subst C
  exact ⟨code,roster,small,cm,rm,ret⟩

/-- All original coded four-real plays can index an actual common large
set via the real bank and the preserved bound \(\omega_2<\kappa\).
The indexed board/event maps and their local certificates are explicit
inputs. No positive sign, board choice or homogeneity is inferred. -/
theorem actual_play_common (bank : output M M.omegaTwo M.omegaOne M.omega B)
    (cover : ∀ u, real M u → ∃ a, M.mem a M.omegaTwo ∧ Occurs M B a u)
    (ord : M.Ordinal κ) (lo : M.mem M.omegaTwo δ) (hi : M.mem δ κ)
    (p : M.Product (M.power M.omega) (M.power M.omega) Pairs)
    (q : M.Product Pairs Pairs Plays)
    (bundle : Bundle M κ μ T P D η) (ultra : Ultra M κ μ)
    (boards : M.Map Boards Plays T) (events : M.Map Events Plays (M.power D))
    (lengths : M.Map Lengths Plays M.omega)
    (exactLength : ∀ u, M.mem u Plays → Length M (M.app Boards u) (M.app Lengths u))
    (large : ∀ u, M.mem u Plays → M.atPair η (M.app Boards u) (M.app Events u)) :
    ∃ X, M.mem X μ ∧ ∀ u, M.mem u Plays → ∀ s, Rising M s (M.app Lengths u) X →
      M.atPair (M.app Events u) (M.app Boards u) s := by
  obtain ⟨code,roster,small,cm,rm,ret⟩ := bank_retract_on_plays bank cover ord lo hi p q
  obtain ⟨_,bm,bc⟩ := compose rm boards
  obtain ⟨_,em,ec⟩ := compose rm events
  obtain ⟨_,lm,lc⟩ := compose rm lengths
  obtain ⟨X,xgood,rows⟩ := common_demand_family bundle ultra small bm em lm
    (fun i hi => by
      rw [bc.equal rm boards bm hi,lc.equal rm lengths lm hi]
      exact exactLength _ (rm.2 _ hi).1)
    (fun i hi => by
      rw [bc.equal rm boards bm hi,ec.equal rm events em hi]
      exact large _ (rm.2 _ hi).1)
  refine ⟨X,xgood,fun u hu => ?_⟩
  have ic := (cm.2 _ hu).1
  have rr := rows _ ic
  rw [bc.equal rm boards bm ic,ec.equal rm events em ic,lc.equal rm lengths lm ic,ret _ hu] at rr
  exact rr

/-- With genuine inverse slot tables for the supplied local boards, the
same global rising assignment realizes every local demand on every
original four-real play, with one internally coded output graph over
the actual play set. -/
theorem actual_play_fusion (bank : output M M.omegaTwo M.omegaOne M.omega B)
    (cover : ∀ u, real M u → ∃ a, M.mem a M.omegaTwo ∧ Occurs M B a u)
    (ord : M.Ordinal κ) (lo : M.mem M.omegaTwo δ) (hi : M.mem δ κ)
    (p : M.Product (M.power M.omega) (M.power M.omega) Pairs)
    (q : M.Product Pairs Pairs Plays)
    (bundle : Bundle M κ μ T P D η) (ultra : Ultra M κ μ) (omega : M.mem M.omega κ)
    (boards : M.Map Boards Plays T) (events : M.Map Events Plays (M.power D))
    (lengths : M.Map Lengths Plays M.omega) (layouts : M.Map Layouts Plays Q)
    (exactLength : ∀ u, M.mem u Plays → Length M (M.app Boards u) (M.app Lengths u))
    (large : ∀ u, M.mem u Plays → M.atPair η (M.app Boards u) (M.app Events u))
    (index : ∀ u, M.mem u Plays → Rising M (M.app Layouts u) (M.app Lengths u) κ) :
    ∃ X a V F, M.mem X μ ∧ Rising M a κ X ∧ M.Product κ X V ∧
      M.Map F Plays (M.power V) ∧
      (∀ u, M.mem u Plays → Rising M (M.app F u) (M.app Lengths u) X ∧
        Change M a (M.app Layouts u) (M.app F u) ∧
        M.atPair (M.app Events u) (M.app Boards u) (M.app F u)) ∧
      ∀ u v k, M.mem u Plays → M.mem v Plays → M.mem k (M.app Lengths u) →
        M.mem k (M.app Lengths v) → M.app (M.app Layouts u) k = M.app (M.app Layouts v) k →
        M.app (M.app F u) k = M.app (M.app F v) k := by
  obtain ⟨code,roster,small,cm,rm,ret⟩ := bank_retract_on_plays bank cover ord lo hi p q
  obtain ⟨_,bm,bc⟩ := compose rm boards
  obtain ⟨_,em,ec⟩ := compose rm events
  obtain ⟨_,lm,lc⟩ := compose rm lengths
  obtain ⟨_,pm,pc⟩ := compose rm layouts
  obtain ⟨X,a,V,F,hX,ar,pv,Fm,rows,overlap,_⟩ := fuse_demand_family bundle ord ultra small omega
    bm em lm pm
    (fun i hi => by
      rw [bc.equal rm boards bm hi,lc.equal rm lengths lm hi]
      exact exactLength _ (rm.2 _ hi).1)
    (fun i hi => by
      rw [bc.equal rm boards bm hi,ec.equal rm events em hi]
      exact large _ (rm.2 _ hi).1)
    (fun i hi => by
      rw [pc.equal rm layouts pm hi,lc.equal rm lengths lm hi]
      exact index _ (rm.2 _ hi).1)
  obtain ⟨G,Gm,Gc⟩ := compose cm Fm
  refine ⟨X,a,V,G,hX,ar,pv,Gm,fun u hu => ?_,fun u v k hu hv ku kv same => ?_⟩
  · have ic := (cm.2 _ hu).1
    have rr := rows _ ic
    rw [bc.equal rm boards bm ic,ec.equal rm events em ic,lc.equal rm lengths lm ic,
      pc.equal rm layouts pm ic,ret _ hu,←Gc.equal cm Fm Gm hu] at rr
    exact rr
  · have iu := (cm.2 _ hu).1
    have iv := (cm.2 _ hv).1
    have kc := overlap _ _ k iu iv
    rw [lc.equal rm lengths lm iu,lc.equal rm lengths lm iv,
      pc.equal rm layouts pm iu,pc.equal rm layouts pm iv,
      ret _ hu,ret _ hv,←Gc.equal cm Fm Gm hu,←Gc.equal cm Fm Gm hv] at kc
    exact kc ku kv same

end IU13B1.RealRun.Native
