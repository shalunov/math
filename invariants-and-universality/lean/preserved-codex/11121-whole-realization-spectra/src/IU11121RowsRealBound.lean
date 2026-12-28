import IU11121RowsAlgebraSize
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


theorem real_codes (R : RandomOver V W k) (all : CodeSupport R)
    (mq : ∀ q, V.mem q Q ↔ V.Map q V.omega V.omega)
    (mf : ∀ f, V.mem f F ↔ V.Map f V.omega R.events)
    (pr : ProdSet V.toSets Q F T) : W.AtMost (W.power W.omega) (R.old T) := by
  obtain ⟨r,hr⟩ := W.relate (W.power W.omega) (R.old T) (W.env R.G)
    (fun z => ∃ q f, z 1 = W.ordered q f ∧ ∀ y, W.mem y (z 0) ↔
      ∃ n e, W.atPair q n y ∧ W.atPair f n e ∧ W.mem e (z 2)) (by sets16410)
  apply disjoint_codes hr
  · intro a ma
    have sub : W.sub a (R.old V.omega) := by
      rw [lift_omega]
      exact (W.laws.power_spec _ _).mp ma
    obtain ⟨s,_,_,_,q,f,hq,oq,hf,ev⟩ := all V.omega (V.refl_bound _) ⟨_,V.laws.infinity.1.1⟩ a sub
    have m := (prod_mem pr).mpr ⟨(mq q).mpr hq,(mf f).mpr hf⟩
    refine ⟨_,(lift_mem R _ _).mpr m,_,_,lift_ordered R q f,?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨x,mx,rfl⟩ := (R.membership _ _).mp (sub _ hy)
      obtain ⟨n,mn,rfl⟩ := oq _ mx
      exact ⟨_,_,(lift_edge R _ _ _).mpr (hq.2 _ mn).2,(lift_edge R _ _ _).mpr (hf.2 _ mn).2,
        (ev _ mn).2.mp hy⟩
    rintro ⟨n,e,qn,fn,hit⟩
    obtain ⟨mq',eq⟩ := lift_map R hq
    obtain ⟨mf',ef⟩ := lift_map R hf
    obtain ⟨i,mi,rfl⟩ := (R.membership _ _).mp (pair_domain mq' qn).1
    rw [← map_at mq' qn,eq i mi]
    rw [← map_at mf' fn,ef i mi] at hit
    exact (ev _ mi).2.mpr hit
  rintro a d _ _ _ _ ⟨q,f,u,h⟩ ⟨s,t,v,l⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := W) (u.symm.trans v)
  exact W.laws.ext a d fun y => (h y).trans (l y).symm

theorem real_bound (R : RandomOver V W V.omegaTwo) (all : CodeSupport R)
    (gch : V.GCH) (small : V.AtMost R.events V.omegaTwo) :
    W.AtMost (W.power W.omega) (R.old V.omegaTwo) := by
  obtain ⟨Q,mq⟩ := V.map_space V.omega V.omega
  obtain ⟨F,mf⟩ := V.map_space V.omega R.events
  obtain ⟨T,ct⟩ := V.cartesian Q F
  have cw : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  have ck := second_infinite V
  have pk := (gch_powers gch).2
  exact ZFCModel.trans (real_codes R all mq mf ct) (old_le R (prod_size ck ct
    (countable_power cw pk (small_omega ck) mq) (countable_power cw pk small mf)))

end
end IU11121.Spectra.FreshRows
