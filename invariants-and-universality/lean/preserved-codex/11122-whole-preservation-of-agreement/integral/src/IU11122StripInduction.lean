import IU11122StripIdentity

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {δ α β : V.obj}

theorem strip_step (a : Probability V.toSets S c η) (b' : Probability V.toSets Y δ ν)
    (ma : V.Map α V.omega c) (mb : V.Map β V.omega δ) (mn : V.mem n V.omega)
    (te : FeeTable V c δ e) (tf : FeeTable V c δ f) (lin : FeeLinear V c δ e)
    (prior : StripLaw V c δ η ν α β n e)
    (rm : RemoveRect V c δ e f (V.app α n) (V.app β n)) :
    StripLaw V c δ η ν α β (V.succ n) f := by
  apply (strip_read a b' tf).mpr
  intro u v z mu mv same
  have prev : HomogeneousStrip V α n u z :=
    fun i x mi => same i x ((V.mem_succ _ _).mpr (.inl mi))
  have last := same n _ ((V.mem_succ _ _).mpr (.inr rfl)) (ma.2 _ mn).2
  obtain ⟨l,d,_,_,cap,dif⟩ := split_events a.1 mu (ma.2 _ mn).1
  obtain ⟨r,dr⟩ := difference V.laws v (V.app β n)
  have mr := b'.1.2.2.1 _ _ _ mv (mb.2 _ mn).1 dr
  have sum := rm _ _ _ _ _ mu mv cap dif dr
  by_cases pos : V.mem z (V.app α n)
  · have hl : l=u := V.laws.ext _ _ fun i =>
      (cap i).trans (and_iff_left_of_imp fun m => (last _ m).mpr pos)
    have hd : d=V.empty := empty_bound fun _ h =>
      (((dif _).mp h).2 ((last _ ((dif _).mp h).1).mpr pos)).elim
    rw [hl,hd,lin.empty te a.1 mv] at sum
    obtain ⟨w,mw,miss,prod⟩ := (strip_read a b' te).mp prior _ _ _ mu mr prev
    refine ⟨w,mw,(missed_step ma mb mn).mpr ?_,?_⟩
    · intro t
      rw [miss t,dr t,and_assoc,imp_iff_right pos]
    rwa [← add_no_charge sum]
  have hl : l=V.empty := empty_bound fun _ h =>
    (pos ((last _ ((cap _).mp h).1).mp ((cap _).mp h).2)).elim
  have hd : d=u := V.laws.ext _ _ fun i =>
    (dif i).trans (and_iff_left_of_imp fun m k => pos ((last _ m).mp k))
  rw [hl,hd,lin.empty te a.1 mr] at sum
  obtain ⟨w,mw,miss,prod⟩ := (strip_read a b' te).mp prior _ _ _ mu mv prev
  refine ⟨w,mw,(missed_step ma mb mn).mpr ?_,?_⟩
  · intro t
    rw [miss t]
    exact and_congr_right fun _ => (and_iff_right (fun m => (pos m).elim)).symm
  rwa [← zero_add_charge sum]

def InitialFee (V : ZFCModel.{0}) (c δ η ν e : V.obj) :=
  ∀ u v, V.mem u c → V.mem v δ → RectProduct V (V.app η u) (V.app ν v) (fee V e u v)

theorem initial_strip (a : Probability V.toSets S c η) (b' : Probability V.toSets Y δ ν)
    (te : FeeTable V c δ e) (init : InitialFee V c δ η ν e) :
    FeeLinear V c δ e ∧ StripLaw V c δ η ν α β V.empty e := by
  constructor
  · apply fee_linear_of te
    intro u v w r mu mv mw mr sp
    have cr := b'.2.2.1 _ mr
    have cut := a.2.2.1
    exact rect_add cr (cut _ mu) (cut _ mv) (cut _ mw)
      (rect_flip (cut _ mu) cr (init _ _ mu mr)) (rect_flip (cut _ mv) cr (init _ _ mv mr))
      (rect_flip (cut _ mw) cr (init _ _ mw mr)) (a.2.2.2.2.2.1 _ _ _ mu mv sp.1 sp.2)
  apply (strip_read a b' te).mpr
  intro u v z mu mv _
  exact ⟨v,mv,fun _ => (and_iff_left (fun i _ _ m => (V.laws.empty_spec i m).elim)).symm,
    init _ _ mu mv⟩

end
end IU11122
