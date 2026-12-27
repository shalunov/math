import IU11122SignedLengthNullHull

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

def OpenOnLine (V : ZFCModel.{0}) (S a : V.obj) :=
  LineOpen V S (fun x => V.mem x a)

theorem dOpenOnLine (V : ZFCModel.{0}) (S a : Nat) :
    V.D (fun z => OpenOnLine V (z S) (z a)) := by
  unfold OpenOnLine LineOpen
  repeat' first | apply dOpenTest | apply dLessQ | apply D.atom | apply D.some |
    apply D.every | apply D.both | apply D.imp

theorem signed_above_code (sq : SignedQ V q) : ∃ r, LessQ V q r := by
  obtain ⟨a,b,hb,rfl|⟨ha,rfl⟩⟩ := sq
  · exact ⟨_,(lessQ_pp hb hb).mpr (times_lt (plus_incr a N.one_pos) hb)⟩
  exact ⟨_,lessQ_iff.mpr ⟨sign_minus ha hb,sign_plus 0 N.one_pos,lt_mp _ _ _ _⟩⟩

theorem ordered_window (cut : SignedCut V x) (tst : OpenTest V l r x) :
    LessQ V l r := by
  obtain ⟨m,q,lt,n⟩ := tst
  have sq := (lessQ_iff.mp lt).1
  exact lessQ_trans (lessQ_iff.mpr ⟨(cut.2.2.1 _ m).1,sq,signed_cross cut m sq n⟩) lt

theorem upper_test_exists (cut : SignedCut V x) :
    ∃ r q, LessQ V q r ∧ ¬ V.mem q x := by
  obtain ⟨q,sq,no⟩ := cut.2.1
  obtain ⟨r,lt⟩ := signed_above_code sq
  exact ⟨r,q,lt,no⟩

theorem open_line_space (hs : ∀ y, V.mem y S ↔ SignedCut V y) :
    OpenOnLine V S S := by
  intro x sx _
  have cut := (hs _).mp sx
  obtain ⟨l,ml⟩ := cut.1
  obtain ⟨r,w⟩ := upper_test_exists cut
  exact ⟨l,r,ordered_window cut ⟨ml,w⟩,⟨ml,w⟩,fun _ h _ => h⟩

theorem open_line_empty (V : ZFCModel.{0}) (S : V.obj) :
    OpenOnLine V S V.empty := fun x _ h => (V.laws.empty_spec x h).elim

theorem open_line_pair (oa : OpenOnLine V S a) (ob : OpenOnLine V S b)
    (un : UnionOf V.toSets a b u) : OpenOnLine V S u := by
  intro x sx h
  rcases (un _).mp h with m|m
  · obtain ⟨l,r,o,t,all⟩ := oa _ sx m
    exact ⟨l,r,o,t,fun y sy hit => (un _).mpr (.inl (all y sy hit))⟩
  obtain ⟨l,r,o,t,all⟩ := ob _ sx m
  exact ⟨l,r,o,t,fun y sy hit => (un _).mpr (.inr (all y sy hit))⟩

theorem open_line_seq (un : UnionSeq V.toSets f u)
    (rows : ∀ n, V.mem n V.omega → OpenOnLine V S (V.app f n)) :
    OpenOnLine V S u := by
  intro x sx h
  obtain ⟨n,mn,m⟩ := (un _).mp h
  obtain ⟨l,r,o,t,all⟩ := rows n mn _ sx m
  exact ⟨l,r,o,t,fun y sy hit => (un _).mpr ⟨n,mn,all y sy hit⟩⟩

/-- At a common point use one of the given lower endpoints and one
of the two upper endpoints, comparing the two nonmember witnesses. -/
theorem open_line_cap (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (oa : OpenOnLine V S a) (ob : OpenOnLine V S b)
    (cap : Intersection V.toSets a b u) : OpenOnLine V S u := by
  intro x sx h
  obtain ⟨ma,mb⟩ := (cap _).mp h
  obtain ⟨l,r,lr,⟨ml,s,sr,ns⟩,aa⟩ := oa _ sx ma
  obtain ⟨p,q,pq,⟨mp,t,tq,nt⟩,bb⟩ := ob _ sx mb
  have cut := (hs _).mp sx
  have lower : ∃ w, V.mem w x ∧ ∀ y, SignedCut V y → V.mem w y → V.mem l y ∧ V.mem p y := by
    have sl := (lessQ_iff.mp lr).1
    have sp := (lessQ_iff.mp pq).1
    by_cases lt : SignedLT V l p
    · exact ⟨p,mp,fun y cy m => ⟨cy.2.2.2 _ _ sl m lt,m⟩⟩
    exact ⟨l,ml,fun y cy m => ⟨m,Classical.byContradiction fun no =>
      lt (signed_cross cy m sp no)⟩⟩
  obtain ⟨w,mw,low⟩ := lower
  have ru := (lessQ_iff.mp lr).2.1
  by_cases lt : LessQ V r q
  · refine ⟨w,r,ordered_window cut ⟨mw,s,sr,ns⟩,⟨mw,s,sr,ns⟩,?_⟩
    intro y sy hy
    obtain ⟨i,j⟩ := low _ ((hs _).mp sy) hy.1
    obtain ⟨v,vr,nv⟩ := hy.2
    exact (cap _).mpr ⟨aa _ sy ⟨i,v,vr,nv⟩,bb _ sy ⟨j,v,lessQ_trans vr lt,nv⟩⟩
  refine ⟨w,q,ordered_window cut ⟨mw,t,tq,nt⟩,⟨mw,t,tq,nt⟩,?_⟩
  intro y sy hy
  obtain ⟨i,j⟩ := low _ ((hs _).mp sy) hy.1
  obtain ⟨v,vq,nv⟩ := hy.2
  have vr : LessQ V v r := by
    obtain ⟨a,b,rv,rq,ab⟩ := vq
    obtain ⟨c,rc⟩ := ru.rise
    have no : ¬ RatLT V.toSets c b := fun h => lt ⟨c,b,rc,rq,h⟩
    obtain ⟨i,j,_,hj,rfl⟩ := read_pos rv.valid.2.1
    obtain ⟨m,n,_,hn,rfl⟩ := read_pos rq.valid.2.1
    obtain ⟨o,p,_,hp,rfl⟩ := read_pos rc.valid.2.1
    refine ⟨_,_,rv,rc,(frac_lt hj hp).mpr ((times_iff hn).mp ?_)⟩
    calc
      _ = i*n*p := by ring
      _ < m*j*p := times_lt ((frac_lt hj hn).mp ab) hp
      _ = m*p*j := by ring
      _ ≤ o*n*j := mul_le_mul_of_nonneg_right (le_of_not_gt fun bad => no ((frac_lt hp hn).mpr bad)) hj.le
      _ = _ := by ring
  exact (cap _).mpr ⟨aa _ sy ⟨i,v,vr,nv⟩,bb _ sy ⟨j,v,vq,nv⟩⟩

end
end IU11122
