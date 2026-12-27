import IU11121RowsAbundance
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


variable {a₁ i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁ U₁ S₁ T₁ F₁ α₁ : W.obj}

def TotalTrace (V : ZFCModel.{0}) (w k i b μ d s c : V.obj) :=
  V.Map s i i ∧ V.InjOn s i ∧ V.Map c i k ∧ TraceNull V i μ d s ∧
  (∀ a j, V.mem a d → LargeDomain V w i μ a → V.mem j k →
    ∃ x, V.mem x i ∧ V.app c x = j ∧ V.atPair a x (V.app s x)) ∧
  ∀ ν, Probability V.toSets i b ν → Atomless V.toSets i ν →
    ∀ a, V.mem a d → AE V.toSets i b ν (NullSection V i μ a) →
      AE V.toSets i b ν (fun x => ¬ V.atPair a x (V.app s x))

theorem null_patch (bi : BorelI V.toSets i b) (trace : TraceNull V i μ d s)
    (pr : Probability V.toSets i b ν) (na : Atomless V.toSets i ν) (ma : V.mem a d)
    (ae : AE V.toSets i b ν (NullSection V i μ a)) :
    AE V.toSets i b ν (fun x => ¬ V.atPair a x (V.app s x)) := by
  obtain ⟨h,sh,sm,no⟩ := trace _ ma
  obtain ⟨mh,zero⟩ := countable_null bi pr na sh sm
  obtain ⟨e,me,ze,yes⟩ := ae
  obtain ⟨t,_,u⟩ := IU11122.prefix_event_pair pr.1 mh me
  obtain ⟨mt,zt⟩ := null_cup pr mh me zero ze u
  exact ⟨_,mt,zt,fun x mx miss => no _ mx (fun h => miss ((u _).mpr (.inl h)))
    (yes _ mx (fun h => miss ((u _).mpr (.inr h))))⟩

theorem total_seed {w' : W.obj} (prep : Prepared R) (cw : V.InfiniteCard w) (nw : V.Next w k)
    (cw' : W.InfiniteCard w') (nw' : W.Next w' (R.old k))
    (bound : W.AtMost (W.power W.omega) (R.old k))
    (lawW : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) :
    ∃ X Y F α s c, RichPair R i₁ b₁ μ₁ p₁ d₁ ρ₁ X Y ∧ Assigned R i₁ F ∧
      W.Map α i₁ (R.old k) ∧ W.InjOn α i₁ ∧
      (∀ x, W.mem x i₁ → ¬ W.mem (W.app α x) (W.app F x) ∧ W.app s x = W.app Y (W.app α x)) ∧
      TotalTrace W w' (R.old k) i₁ b₁ μ₁ d₁ s c := by
  have big : ¬ V.AtMost k V.omega := fun h => smaller nw.1 nw.2.1
    (ZFCModel.trans h (small_omega cw))
  obtain ⟨X,Y,rich⟩ := rich_pair prep big lawW
  obtain ⟨_,_,gr⟩ := rich.2.2.1
  obtain ⟨F,asg,ev⟩ := prep.2.2.2.2.2 _ lawW.1.1.1
  obtain ⟨D,α,c,s,hd,sel,inj⟩ := color lawW cw' nw' bound asg.1
    (fun x hx => ⟨(asg.2 _ hx).1,(asg.2 _ hx).2.1⟩) gr.2.2.1 gr.2.2.2.1
  have trace := seed_avoids rich.2.1 (ev _ _ _ _ _ lawW) sel
  refine ⟨X,Y,F,α,s,c,rich,asg,sel.1,sel.2.1,sel.2.2.2.2.1,sel.2.2.2.1,inj,sel.2.2.1,trace,?_,?_⟩
  · intro a j ma domain mj
    exact sel.2.2.2.2.2 _ _ ((hd _).mpr ⟨ma,ample_sections cw nw nw' rich ma domain⟩) mj
  exact fun _ pr na _ ma => null_patch lawW.1.1 trace pr na ma

end
end IU11121.Spectra.FreshRows
