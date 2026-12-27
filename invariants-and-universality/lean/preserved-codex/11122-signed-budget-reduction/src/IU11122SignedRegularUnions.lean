import IU11122RegularUnionEnvelope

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

theorem regular_empty (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (pr : Probability V.toSets S c η) : LineRegular V S c η V.empty := by
  have em := empty_measurable_line pr.1
  exact ⟨em,fun _ _ =>
    ⟨_,_,_,em,open_line_empty _ _,pr.1.2.1,open_line_space hs,em,empty_line_small pr _,
      fun _ h => h,fun _ h _ => h,fun _ h _ => h⟩⟩

theorem regular_prefixes (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (pr : Probability V.toSets S c η) (pref : Prefixes V c f g)
    (reg : ∀ n, V.mem n V.omega → LineRegular V S c η (V.app f n)) :
    ∀ n, V.mem n V.omega → LineRegular V S c η (V.app g n) := by
  obtain ⟨R,read⟩ := regular_class pr
  have test (n) (mn : V.mem n V.omega) :
      (∃ a, V.atPair g n a ∧ V.mem a R) ↔ LineRegular V S c η (V.app g n) := by
    constructor
    · rintro ⟨a,ga,h⟩
      rw [map_at pref.1 ga]
      exact (read _).mp h
    exact fun h => ⟨_,(pref.1.2 _ mn).2,(read _).mpr h⟩
  have ind := V.induct (push g (V.env R))
    (fun z => ∃ a, V.atPair (z 1) (z 0) a ∧ V.mem a (z 2)) (by int16410)
  have alln : ∀ n, V.mem n V.omega → ∃ a, V.atPair g n a ∧ V.mem a R := by
    apply ind
    · apply (test _ V.laws.infinity.1.1).mpr
      rw [pref.2.1]
      exact regular_empty hs pr
    intro n mn prev
    exact (test _ (V.laws.infinity.1.2 _ mn)).mpr
      (regular_cup hs pr ((test n mn).mp prev) (reg _ mn) (pref.2.2 _ mn))
  exact fun n mn => (test n mn).mp (alln n mn)

/-- Open approximation uses the full shifted budget. For the closed
approximation use an internal prefix leaving a small remainder. -/
theorem regular_countable_cup (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (pr : Probability V.toSets S c η)
    (mf : V.Map f V.omega c) (un : UnionSeq V.toSets f a)
    (reg : ∀ n, V.mem n V.omega → LineRegular V S c η (V.app f n)) :
    LineRegular V S c η a := by
  refine ⟨pr.1.2.2.2 _ _ mf un,fun m hm => ?_⟩
  have p := double_pos hm
  have pp := double_pos p
  obtain ⟨u,w,mu,ou,au,mw,sw,out⟩ := outer_regular_union pr mf un reg p
  obtain ⟨g,pref,rd⟩ := measurable_prefixes pr.1 mf
  obtain ⟨n,t,mn,mt,dif,st⟩ :=
    small_remainder pr pref.1 pref.increasing (pref.union mf un) pp
  obtain ⟨i,v,k,_,_,mv,ov,mk,sk,up,lo,err⟩ := (regular_prefixes hs pr pref reg n mn).2 _ pp
  obtain ⟨e,me,ue⟩ := prefix_event_pair pr.1 mt mk
  obtain ⟨b,mb,ub⟩ := prefix_event_pair pr.1 mw me
  refine ⟨u,v,b,mu,ou,mv,ov,mb,small_cup pr mw me ub hm sw (small_cup pr mt mk ue p st sk),
    au,?_,?_⟩
  · intro z sz na
    apply lo z sz
    intro mem
    obtain ⟨j,hj,h⟩ := (rd n mn z).mp mem
    exact na ((un z).mpr ⟨j,V.omega_ord.1 _ mn _ hj,h⟩)
  intro z zu zv
  apply (ub z).mpr
  by_cases za : V.mem z a
  · apply Or.inr
    apply (ue z).mpr
    by_cases zg : V.mem z (V.app g n)
    · exact .inr (err z (up z zg) zv)
    exact .inl ((dif z).mpr ⟨za,zg⟩)
  exact .inl (out z zu za)

end
end IU11122
