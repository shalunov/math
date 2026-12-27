import IU11121WindowMaximum
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
open IU11121.Extension IU11121.Forcing IU16410.CohenRealization
variable {b' c' f' g' : V.obj}
variable (H : Data V j x b c f g) (K' : Data V i y b' c' f' g') (L' : Lens V j x i y h p)

include H K' L'
/-- The pullback of the smaller probability algebra is a regular embedding.
The witness is a ground event, with the order taken modulo null sets. -/
theorem reduction_condition (hr : Positive V.toSets b g r) :
    ∃ q, Positive V.toSets b' g' q ∧
    ∀ a, Refines (randomOrder V.laws K'.probability) a q →
      ∃ t, Positive V.toSets b g t ∧ Window V r p a t := by
  obtain ⟨J,jj⟩ := blind_exists H K' L' hr.1
  obtain ⟨e,he,mx⟩ := blind_max H K' L' hr.1 jj
  obtain ⟨me,t,wt,zt⟩ := (jj _).mp he
  obtain ⟨q,dq⟩ := difference V.laws y e
  have mq := K'.diff K'.probability.1.2.1 me dq
  have sub := (V.laws.power_spec x r).mp (H.alg.2.1.1 r hr.1)
  have pos : Positive V.toSets b' g' q := by
    refine ⟨mq,fun zero => hr.2 ?_⟩
    obtain ⟨a,ma,pre⟩ := (L'.meas H K').2 q mq
    apply split_null V.laws H.probability hr.1 ma ((L'.law H K' mq pre).2.trans zero)
    intro z _ dz
    have eq := V.laws.ext z t (by
      intro w
      rw [dz,window_iff L'.mp sub wt,pre,dq]
      have hy := fun m => (L'.mp.2 _ (sub w m)).1
      exact ⟨fun ⟨m,l⟩ => ⟨m,Classical.byContradiction fun h => l ⟨sub _ m,hy m,h⟩⟩,
        fun ⟨m,l⟩ => ⟨m,fun h => h.2.2 l⟩⟩)
    exact eq.symm ▸ zt
  refine ⟨q,pos,?_⟩
  intro a le
  have pa : Positive V.toSets b' g' a := le.1
  obtain ⟨u,mu,wu⟩ := window_exists H K' L' hr.1 pa.1
  refine ⟨u,⟨mu,fun nil => pa.2 ?_⟩,wu⟩
  obtain ⟨v,dv,zv⟩ := mx a ((jj _).mpr ⟨pa.1,u,wu,nil⟩)
  obtain ⟨w,dw,zw⟩ := (show Stronger V.toSets g' a q from le.2.2)
  apply split_null V.laws K'.probability pa.1 (K'.diff pa.1 me dv) zv
  intro z mz dz
  have sw : V.sub z w := by
    intro l ml
    obtain ⟨m,n⟩ := (dz _).mp ml
    exact (dw _).mpr ⟨m,fun h => n ((dv _).mpr ⟨m,((dq _).mp h).2⟩)⟩
  have sub' := IU11122.measure_mono K'.probability mz (K'.diff pa.1 mq dw) sw
  rw [zw] at sub'
  exact V.laws.ext _ _ fun l => ⟨sub' l,fun m => (V.laws.empty_spec _ m).elim⟩

def Trace (V : ZFCModel.{0}) (b' x p : V.obj) (G : Set V.obj) : Set V.obj :=
  {a | V.mem a b' ∧ ∃ t, Pre V.toSets x p a t ∧ t ∈ G}

variable {G : Set V.obj} (gen : Generic (randomOrder V.laws H.probability) G)
include gen
theorem trace_positive (ha : a ∈ Trace V b' x p G) : Positive V.toSets b' g' a := by
  obtain ⟨ma,t,pre,h⟩ := ha
  exact ⟨ma,fun z => (gen.valid _ h).2 ((L'.law H K' ma pre).2.trans z)⟩

omit H K' L' gen in
theorem trace_accepts (ha : V.mem a b') (pre : Pre V.toSets x p a t) :
    a ∈ Trace V b' x p G ↔ t ∈ G := by
  refine ⟨?_,fun ht => ⟨ha,t,pre,ht⟩⟩
  rintro ⟨_,d,pr,h⟩
  exact (V.laws.ext _ _ fun z => (pr z).trans (pre z).symm) ▸ h

end
end IU11121.Spectra
