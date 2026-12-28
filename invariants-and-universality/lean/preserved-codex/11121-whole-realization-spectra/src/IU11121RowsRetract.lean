import IU11121RowsJointSampler
import IU11122ImageBorel
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem standard_retract (bi : BorelI V.toSets i b) (std : Standard V.toSets i b y c) :
    ∃ f k, Meas V.toSets y c i b f ∧ Meas V.toSets i b y c k ∧
      ∀ z, V.mem z y → V.app k (V.app f z) = z := by
  obtain ⟨ne,sy,a,f,ma,sub,mf,inj,onto,tr⟩ := std
  have empty : ∃ z, V.mem z y := by
    by_contra bad
    exact ne (V.laws.ext _ _ fun z => iff_of_false (fun h => bad ⟨z,h⟩) (V.laws.empty_spec z))
  obtain ⟨z,mz⟩ := empty
  obtain ⟨r,hr⟩ := V.relate i y (push a (push f (V.env z)))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 1) (s 0)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by sets16410)
  obtain ⟨k,mk,ev⟩ := select hr (by
    intro u _
    by_cases h : V.mem u a
    · obtain ⟨v,mv,rfl⟩ := onto _ h
      exact ⟨v,mv,fun _ => (mf.2 _ mv).2,fun no => (no h).elim⟩
    exact ⟨z,mz,fun hit => (h hit).elim,fun _ => rfl⟩)
  have left (v) (m : V.mem v y) : V.app k (V.app f v) = v :=
    inj _ _ (mk.2 _ (sub _ (mf.2 _ m).1)).1 m
      (map_at mf ((ev _ (sub _ (mf.2 _ m).1)).1 (mf.2 _ m).1))
  refine ⟨f,k,⟨⟨mf.1,fun _ m => ⟨sub _ (mf.2 _ m).1,(mf.2 _ m).2⟩⟩,?_⟩,⟨mk,?_⟩,left⟩
  · intro e me
    obtain ⟨w,hw⟩ := V.cut y (push f (V.env e))
      (fun s => ∃ t, V.atPair (s 1) (s 0) t ∧ V.mem t (s 2)) (by sets16410)
    have pre : Pre V.toSets y f e w := (pull_iff mf).mp hw
    exact ⟨w,(tr _).mpr ⟨e,me,pre⟩,pre⟩
  intro e me
  obtain ⟨w,mw,h⟩ := (tr _).mp me
  obtain ⟨d,md,cap⟩ := cap_meas bi.2.1 ma mw
  have hread (u) (mu : V.mem u i) : V.mem (V.app k u) e ↔
      V.mem u d ∨ (¬ V.mem u a ∧ V.mem z e) := by
    rw [cap]
    by_cases ha : V.mem u a
    · have eq := map_at mf (show V.atPair f (V.app k u) u from (ev _ mu).1 ha)
      rw [h,and_iff_right (mk.2 _ mu).1,eq]
      tauto
    have eq : V.app k u = z := (ev _ mu).2 ha
    rw [eq]
    tauto
  have di := (V.laws.power_spec _ _).mp (bi.2.1.1 _ md)
  by_cases hit : V.mem z e
  · obtain ⟨h,dif⟩ := difference V.laws i a
    have mh := bi.2.1.2.2.1 _ _ _ bi.2.1.2.1 ma dif
    obtain ⟨t,mt,un⟩ := IU11122.prefix_event_pair bi.2.1 md mh
    refine ⟨_,mt,?_⟩
    intro u
    rw [un,dif]
    by_cases mu : V.mem u i
    · rw [hread _ mu];tauto
    have no : ¬ V.mem u d := fun m => mu (di _ m)
    tauto
  refine ⟨_,md,?_⟩
  intro u
  by_cases mu : V.mem u i
  · rw [hread _ mu];tauto
  exact iff_of_false (fun m => mu (di _ m)) (fun m => mu m.1)

theorem measurable_follow (mf : Meas V.toSets x b y c f)
    (mg : Meas V.toSets y c z d g) :
    ∃ h, Meas V.toSets x b z d h ∧ ∀ t, V.mem t x → V.app h t = V.app g (V.app f t) := by
  obtain ⟨h,mh,read⟩ := IU11122.compose_internal mf.1 mg.1
  refine ⟨h,⟨mh,?_⟩,read⟩
  intro a ma
  obtain ⟨t,mt,pre⟩ := mg.2 _ ma
  obtain ⟨u,mu,pu⟩ := mf.2 _ mt
  refine ⟨_,mu,fun i => (pu _).trans (and_congr_right fun m => ?_)⟩
  rw [pre,and_iff_right (mf.1.2 _ m).1,read _ m]

end
end IU11121.Spectra.FreshRows
