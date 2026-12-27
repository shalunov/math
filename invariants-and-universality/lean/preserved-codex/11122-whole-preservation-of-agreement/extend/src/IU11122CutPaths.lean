import IU11122RoundedTransitions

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

theorem transition_continuous (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (ca : SignedCut V a) (cb : SignedCut V b) (hd : 0 < D)
    (mg : V.Map g S S) (read : ∀ x, V.mem x S →
      RoundedTransition V A.val B.val D.val a b x (V.app g x)) : LineContinuous V S g := by
  refine ⟨mg,?_⟩
  intro q _
  constructor
  · intro x mx hit
    obtain ⟨r,lt,row⟩ := (read _ mx _).mp hit
    have cx := (hs _).mp mx
    obtain ⟨_,_,win,h⟩ := transition_open cx row
    exact ⟨_,_,ordered_window cx win,win,
      fun _ my wy => (read _ my _).mpr ⟨_,lt,h _ ((hs _).mp my) wy⟩⟩
  rintro x mx ⟨p,pq,no⟩
  have cx := (hs _).mp mx
  obtain ⟨r,pr,rq⟩ := lessQ_between pq
  obtain ⟨s,rs,sq⟩ := lessQ_between rq
  have off : ¬TransitionRow V A.val B.val D.val a b x r :=
    fun t => no ((read _ mx _).mpr ⟨_,pr,t⟩)
  obtain ⟨_,_,win,h⟩ := transition_off ca cb cx hd rs off
  refine ⟨_,_,ordered_window cx win,win,?_⟩
  intro y my wy
  have cy := (hs _).mp my
  refine ⟨_,sq,?_⟩
  intro hit
  obtain ⟨t,st,row⟩ := (read _ my _).mp hit
  exact (transition_off ca cb cy hd st (h _ cy wy)).at_self cy row

theorem transition_ends (ca : SignedCut V a) (cb : SignedCut V b)
    (cx : SignedCut V x) (cy : SignedCut V y)
    (hd : 0 < D) (tl : Tick A B D l) (tr : Tick (A+1) B D r)
    (nl : ¬V.mem l x) (mr : V.mem r y)
    (left : RoundedTransition V A.val B.val D.val a b x u)
    (right : RoundedTransition V A.val B.val D.val a b y v) : u=a ∧ v=b := by
  constructor
  · apply V.laws.ext
    intro q
    rw [left]
    constructor
    · rintro ⟨s,lt,⟨m,_⟩|⟨_,_,_,rfl,h,⟨m,_⟩|⟨_,hit⟩⟩⟩
      · exact cut_below ca lt m
      · exact cut_below ca lt m
      exact (nl (cut_below cx (stair_range hd tl tr (stair_raw.mp h)).1.1 hit)).elim
    intro m
    obtain ⟨s,ms,lt⟩ := cut_round ca m
    obtain ⟨i,j,h⟩ := stair_exists A B D (lessQ_iff.mp lt).2.1
    exact ⟨_,lt,.inr ⟨_,_,_,rfl,stair_raw.mpr h,.inl ⟨ms,_,(stair_range hd tl tr h).2.1,nl⟩⟩⟩
  apply V.laws.ext
  intro q
  rw [right]
  constructor
  · rintro ⟨s,lt,⟨_,m⟩|⟨_,_,_,rfl,h,⟨_,under⟩|⟨m,_⟩⟩⟩
    · exact cut_below cb lt m
    · exact (under.no cy (cut_below cy (stair_range hd tl tr (stair_raw.mp h)).2.2 mr)).elim
    exact cut_below cb lt m
  intro m
  obtain ⟨s,ms,lt⟩ := cut_round cb m
  obtain ⟨i,j,h⟩ := stair_exists A B D (lessQ_iff.mp lt).2.1
  exact ⟨_,lt,.inr ⟨_,_,_,rfl,stair_raw.mpr h,.inr ⟨ms,cut_below cy (stair_range hd tl tr h).1.2 mr⟩⟩⟩

def CutPath (V : ZFCModel.{0}) (S f x y g : V.obj) :=
  LineContinuous V S g ∧ V.app g x = V.app f x ∧ V.app g y = V.app f y ∧
    ∀ z, V.mem z S → BetweenValues V (V.app f x) (V.app f y) (V.app g z)

theorem cut_path (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (mf : V.Map f S S) (mx : V.mem x S) (my : V.mem y S) (le : V.sub x y) :
    ∃ g, CutPath V S f x y g := by
  have ca := (hs _).mp (mf.2 _ mx).1
  have cb := (hs _).mp (mf.2 _ my).1
  by_cases rev : V.sub y x
  · obtain rfl := sub_eq (V:=V) le rev
    obtain ⟨g,mg,read⟩ := transition_map hs ca ca V.empty V.empty V.one
    have between := fun z mz => rounded_between ca ca (read z mz)
    have eq : V.app g x = V.app f x := by
      rcases between x mx with h|h <;> exact sub_eq (V:=V) h.2 h.1
    exact ⟨_,transition_continuous (A:=0) (B:=0) hs ca ca N.one_pos mg read,eq,eq,between⟩
  have cx := (hs _).mp mx
  have cy := (hs _).mp my
  obtain ⟨A,B,D,hd,_,_,tl,tr,nl,mr⟩ := internal_transition cx cy rev
  obtain ⟨g,mg,read⟩ := transition_map hs ca cb A.val B.val D.val
  obtain ⟨a,b⟩ := transition_ends ca cb cx cy hd tl tr nl mr (read _ mx) (read _ my)
  exact ⟨_,transition_continuous hs ca cb hd mg read,a,b,
    fun _ mz => rounded_between ca cb (read _ mz)⟩

end
end IU11122
