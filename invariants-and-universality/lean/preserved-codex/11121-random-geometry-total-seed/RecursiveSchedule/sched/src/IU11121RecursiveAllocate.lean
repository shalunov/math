import IU11121RecursiveUsed
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {M : V.obj}
variable (slot : Slot V i k K J M) (sc : Schedule V F f g Y D M r)
variable (cw : V.InfiniteCard w) (nw : V.Next w k) (clock : Clock V k i Z f g)
    (pr : ProdSet V.toSets d k Z)
    (sup : ∀ x, V.mem x i → V.sub (V.app F x) k ∧ V.AtMost (V.app F x) w)
    (mf : V.Map F i X)

theorem collide {q q' : V.obj} (m : V.Map f i k) (inj : V.InjOn f i)
    (e : V.atPair f q n) (h : V.atPair f q' n) : q = q' :=
  inj _ _ (pair_domain m e).1 (pair_domain m h).1 ((map_at m e).trans (map_at m h).symm)

include cw sup in
theorem blocked (hx : V.mem x i) (uk : V.sub U k) (um : V.AtMost U w) :
    ∃ t, V.sub t k ∧ V.AtMost t w ∧ V.sub U t ∧ V.sub (V.app F x) t :=
  Extension.double_bound (V := V) cw uk (sup _ hx).1 um (sup _ hx).2

include slot sc cw nw clock pr sup mf
theorem allocate (ne : ∃ x, V.mem x i) (large : ∀ e, V.mem e D → Ample V w k i Y e)
    (hn : V.mem n k) (prev : ∀ m, V.mem m n → ∃ v, V.atPair r m v) :
    ∃ v, V.atPair r n v := by
  obtain ⟨H,U,hm,um,uk,used,used'⟩ := earlier slot sc (below_next nw cw hn)
  have fresh (x a j) (hx : V.mem x i) (ha : V.mem a k) (hj : V.mem j k)
      (nx : ¬ V.mem x H) (na : ¬ V.mem a U) (out : ¬ V.mem a (V.app F x))
      (task : Task V f g Y D n x a j) : ∃ v, V.atPair r n v := by
    refine sc.2.2.2 _ _ _ _ (slot.test.mpr ⟨hn,hx,ha,hj⟩)
      ⟨⟨fun _ e h => out ((map_at mf e).symm ▸ h),task⟩,prev,?_⟩
    intro m y b l mn e
    exact ⟨fun eq => (nx (eq.symm ▸ (used _).mpr ⟨_,_,_,mn,e⟩)).elim,
      fun eq => (na (eq.symm ▸ used' _ _ _ _ mn e)).elim⟩
  by_cases request : ∃ u e j, V.atPair g u n ∧ u = V.ordered e j ∧ V.mem e D
  · obtain ⟨_,e,j,gn,rfl,ed⟩ := request
    have jk := ((prod_mem pr).mp (pair_domain clock.2.1 gn).1).2
    obtain ⟨x,hx,nx,pick⟩ := large e ed H hm
    obtain ⟨t,_,tm,ut,ft⟩ := blocked cw sup hx uk um
    obtain ⟨a,y,ha,avoid,ay,xy⟩ := pick _ tm
    refine fresh x a j hx ha jk nx (mt (ut _) avoid) (mt (ft _) avoid)
      ⟨fun _ e => (clock.2.2.2.2 _ _ _ e gn).elim,?_⟩
    intro u d v un eq _
    have eq' := collide clock.2.1 clock.2.2.2.1 gn un
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (eq'.trans eq)
    exact ⟨rfl,y,ay,xy⟩
  have choice : ∃ x, V.mem x i ∧ ∀ z, V.atPair f z n → z = x := by
    by_cases point : ∃ x, V.atPair f x n
    · obtain ⟨x,h⟩ := point
      exact ⟨x,(pair_domain clock.1 h).1,fun _ m => collide clock.1 clock.2.2.1 m h⟩
    obtain ⟨x,h⟩ := ne
    exact ⟨_,h,fun _ m => (point ⟨_,m⟩).elim⟩
  obtain ⟨x,hx,eq⟩ := choice
  have task (a j) : Task V f g Y D n x a j :=
    ⟨eq,fun u e v h l m => (request ⟨u,e,v,h,l,m⟩).elim⟩
  by_cases seen : V.mem x H
  · obtain ⟨m,a,j,_,e⟩ := (used _).mp seen
    obtain ⟨_,_,ha,hj⟩ := in_slot slot sc e
    exact sc.2.2.2 _ _ _ _ (slot.test.mpr ⟨hn,hx,ha,hj⟩)
      ⟨⟨(sc.2.2.1 _ _ _ _ e).1.1,task _ _⟩,prev,fun _ _ _ _ _ h =>
        consistent slot sc nw.1.1 e h⟩
  obtain ⟨t,_,tm,ut,ft⟩ := blocked cw sup hx uk um
  have pick : ∃ a, V.mem a k ∧ ¬ V.mem a t := by
    by_contra no
    exact smaller nw.1 nw.2.1 (ZFCModel.trans (sub_bound (fun a h =>
      by_contra fun miss => no ⟨a,h,miss⟩)) tm)
  obtain ⟨a,ha,avoid⟩ := pick
  exact fresh x a n hx ha hn seen (mt (ut _) avoid) (mt (ft _) avoid) (task a n)

end
end IU11121.Spectra.Recursive
