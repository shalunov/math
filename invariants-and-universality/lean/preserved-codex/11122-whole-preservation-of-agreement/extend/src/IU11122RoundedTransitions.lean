import IU11122TransitionRows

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

def RoundedTransition (V : ZFCModel.{0}) (i j d a b x y : V.obj) :=
  ∀ q, V.mem q y ↔ ∃ r, LessQ V q r ∧ TransitionRow V i j d a b x r

theorem dRoundedTransition (V : ZFCModel.{0}) (i j d a b x y : Nat) :
    V.D (fun s => RoundedTransition V (s i) (s j) (s d) (s a) (s b) (s x) (s y)) := by
  unfold RoundedTransition
  repeat' first | apply dTransitionRow | apply dLessQ | apply D.every | apply D.iff | apply D.both | apply D.some | apply D.atom

def BetweenValues (V : ZFCModel.{0}) (a b y : V.obj) :=
  (V.sub a y ∧ V.sub y b) ∨ (V.sub b y ∧ V.sub y a)

theorem rounded_between (ca : SignedCut V a) (cb : SignedCut V b)
    (r : RoundedTransition V i j d a b x y) : BetweenValues V a b y := by
  have low (q) (ha : V.mem q a) (le : V.sub a b) : V.mem q y := by
    obtain ⟨_,mr,lt⟩ := cut_round ca ha
    exact (r _).mpr ⟨_,lt,.inl ⟨mr,le _ mr⟩⟩
  have up (q) (hy : V.mem q y) : V.mem q a ∨ V.mem q b := by
    obtain ⟨k,lt,c⟩ := (r _).mp hy
    rcases c with ⟨m,_⟩|⟨_,_,_,_,_,⟨m,_⟩|⟨m,_⟩⟩
    · exact .inl (cut_below ca lt m)
    · exact .inl (cut_below ca lt m)
    exact .inr (cut_below cb lt m)
  rcases cut_total ca cb with le|le
  · exact .inl ⟨fun _ m => low _ m le,fun _ h => (up _ h).elim (le _) id⟩
  refine .inr ⟨?_,fun _ h => (up _ h).elim id (le _)⟩
  intro q mq
  obtain ⟨_,mr,lt⟩ := cut_round cb mq
  exact (r _).mpr ⟨_,lt,.inl ⟨le _ mr,mr⟩⟩

theorem rounded_cut (ca : SignedCut V a) (cb : SignedCut V b)
    (h : RoundedTransition V i j d a b x y) : SignedCut V y := by
  have ends (u v) (cu : SignedCut V u) (cv : SignedCut V v)
      (lo : V.sub u y ∧ V.sub y v) :
      (∃ q, V.mem q y) ∧ (∃ q, SignedQ V q ∧ ¬V.mem q y) := by
    obtain ⟨p,m⟩ := cu.1
    obtain ⟨q,sq,n⟩ := cv.2.1
    exact ⟨⟨_,lo.1 _ m⟩,_,sq,fun k => n (lo.2 _ k)⟩
  obtain ⟨ne,proper⟩ := (rounded_between ca cb h).elim (ends _ _ ca cb) (ends _ _ cb ca)
  refine ⟨ne,proper,?_,?_⟩
  · intro q m
    obtain ⟨r,lt,t⟩ := (h _).mp m
    obtain ⟨s,qs,sr⟩ := lessQ_between lt
    exact ⟨(lessQ_iff.mp lt).1,_,(h _).mpr ⟨_,sr,t⟩,(lessQ_iff.mp qs).2.2⟩
  intro q r sq mr lt
  obtain ⟨s,rs,t⟩ := (h _).mp mr
  exact (h _).mpr ⟨_,lessQ_trans (lessQ_iff.mpr ⟨sq,(lessQ_iff.mp rs).1,lt⟩) rs,t⟩

theorem transition_map (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (ca : SignedCut V a) (cb : SignedCut V b) (i j d : V.obj) :
    ∃ g, V.Map g S S ∧ ∀ x, V.mem x S → RoundedTransition V i j d a b x (V.app g x) := by
  obtain ⟨Q,sq⟩ := signed_pool V
  obtain ⟨R,rel⟩ := V.relate S S (push i (push j (push d (push a (V.env b)))))
    (fun z => RoundedTransition V (z 2) (z 3) (z 4) (z 5) (z 6) (z 0) (z 1))
    (dRoundedTransition V 5 6 7 8 9 0 1)
  change V.Rel S S R (RoundedTransition V i j d a b) at rel
  apply select rel
  intro x _
  obtain ⟨y,hy⟩ := V.cut Q (push i (push j (push d (push a (push b (V.env x))))))
    (fun z => ∃ r, LessQ V (z 0) r ∧ TransitionRow V (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) r)
    (D.some ((dLessQ V 1 0).both (dTransitionRow V 2 3 4 5 6 7 0)))
  have test : RoundedTransition V i j d a b x y := fun q =>
    (hy _).trans (and_iff_right_of_imp fun ⟨_,lt,_⟩ => (sq _).mpr (lessQ_iff.mp lt).1)
  exact ⟨_,(hs _).mpr (rounded_cut ca cb test),test⟩

end
end IU11122
