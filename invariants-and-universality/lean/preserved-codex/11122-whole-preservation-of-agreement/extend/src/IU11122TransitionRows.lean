import IU11122GapThresholds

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

def TransitionRow (V : ZFCModel.{0}) (i j d a b x q : V.obj) :=
  (V.mem q a ∧ V.mem q b) ∨
    ∃ u v w, w = V.ordered u v ∧ RawStair V i j d q w ∧
      ((V.mem q a ∧ UnderCode V x v) ∨ (V.mem q b ∧ V.mem u x))

theorem dTransitionRow (V : ZFCModel.{0}) (i j d a b x q : Nat) :
    V.D (fun s => TransitionRow V (s i) (s j) (s d) (s a) (s b) (s x) (s q)) := by
  unfold TransitionRow
  repeat' first | apply dRawStair | apply dUnderCode | apply D.orderedEq | apply D.either | apply D.both | apply D.some | apply D.atom

def LocalWindow (V : ZFCModel.{0}) (x : V.obj) (P : V.obj → Prop) :=
  ∃ l r, OpenTest V l r x ∧ ∀ y, SignedCut V y → OpenTest V l r y → P y

theorem LocalWindow.weaken {P R : V.obj → Prop} (h : LocalWindow V x P)
    (imp : ∀ y, SignedCut V y → P y → R y) : LocalWindow V x R := by
  obtain ⟨_,_,win,hit⟩ := h
  exact ⟨_,_,win,fun _ cy t => imp _ cy (hit _ cy t)⟩

theorem LocalWindow.at_self {P : V.obj → Prop} (h : LocalWindow V x P) (cx : SignedCut V x) :
    P x := by
  obtain ⟨_,_,win,hit⟩ := h
  exact hit _ cx win

theorem trivial_window {P : V.obj → Prop} (cx : SignedCut V x)
    (all : ∀ y, SignedCut V y → P y) : LocalWindow V x P := by
  obtain ⟨l,m⟩ := cx.1
  obtain ⟨r,hit⟩ := upper_test_exists cx
  exact ⟨_,_,⟨m,hit⟩,fun y cy _ => all y cy⟩

theorem transition_open (cx : SignedCut V x) (row : TransitionRow V i j d a b x q) :
    LocalWindow V x (fun y => TransitionRow V i j d a b y q) := by
  rcases row with common|⟨u,v,w,eq,st,⟨qa,left⟩|⟨qb,right⟩⟩
  · exact trivial_window cx (fun _ _ => .inl common)
  · obtain ⟨_,_,win,read⟩ := member_negative_side cx left
    exact ⟨_,_,win,fun _ cy t => .inr ⟨u,v,w,eq,st,.inl ⟨qa,read _ cy t⟩⟩⟩
  obtain ⟨_,_,win,read⟩ := member_positive_side cx right
  exact ⟨_,_,win,fun _ cy t => .inr ⟨u,v,w,eq,st,.inr ⟨qb,read _ cy t⟩⟩⟩

theorem transition_off (ca : SignedCut V a) (cb : SignedCut V b) (cx : SignedCut V x)
    (hd : 0 < D) (lt : LessQ V q r)
    (no : ¬TransitionRow V A.val B.val D.val a b x q) :
    LocalWindow V x (fun y => ¬ TransitionRow V A.val B.val D.val a b y r) := by
  obtain ⟨m,qm,mr⟩ := lessQ_between lt
  obtain ⟨u,v,sq⟩ := stair_exists A B D (lessQ_iff.mp lt).1
  obtain ⟨i,j,sm⟩ := stair_exists A B D (lessQ_iff.mp qm).2.1
  obtain ⟨ui,jv⟩ := stair_nested hd qm sq sm
  by_cases qa : V.mem q a
  · have nb : ¬ V.mem r b := fun h => no (.inl ⟨qa,cut_below cb lt h⟩)
    have jx : V.mem j x := Classical.byContradiction fun n =>
      no (.inr ⟨_,_,_,rfl,stair_raw.mpr sq,.inl ⟨qa,j,jv,n⟩⟩)
    obtain ⟨_,_,win,hit⟩ := member_positive_side cx jx
    refine ⟨_,_,win,?_⟩
    rintro y cy t (⟨_,rb⟩|⟨e,f,_,rfl,st,⟨_,under⟩|⟨rb,_⟩⟩)
    · exact nb rb
    · exact under.no cy (cut_below cy (stair_nested hd mr sm (stair_raw.mp st)).2 (hit _ cy t))
    exact nb rb
  have na : ¬V.mem r a := fun h => qa (cut_below ca lt h)
  by_cases qb : V.mem q b
  · have nx : ¬V.mem u x := fun m => no (.inr ⟨_,_,_,rfl,stair_raw.mpr sq,.inr ⟨qb,m⟩⟩)
    obtain ⟨_,_,win,hit⟩ := member_negative_side cx (show UnderCode V x i from ⟨u,ui,nx⟩)
    refine ⟨_,_,win,?_⟩
    rintro y cy t (⟨ra,_⟩|⟨e,f,_,rfl,st,⟨ra,_⟩|⟨_,ey⟩⟩)
    · exact na ra
    · exact na ra
    exact (hit _ cy t).no cy (cut_below cy (stair_nested hd mr sm (stair_raw.mp st)).1 ey)
  apply trivial_window cx
  rintro y cy (⟨ra,_⟩|⟨_,_,_,_,_,⟨ra,_⟩|⟨rb,_⟩⟩)
  · exact na ra
  · exact na ra
  exact qb (cut_below cb lt rb)

end
end IU11122
