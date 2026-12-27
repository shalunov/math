import IU11122PathAssembly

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

theorem same_gap_of_free (hs : ∀ z, V.mem z S ↔ SignedCut V z) (st : V.sub T S)
    (mx : V.mem x S) (my : V.mem y S)
    (free : ∀ t, V.mem t T → (V.sub x t → V.sub t y → False) ∧
      (V.sub y t → V.sub t x → False)) : SameGap V T x y := by
  intro t mt
  obtain ⟨a,b⟩ := free t mt
  have ct := (hs _).mp (st _ mt)
  have xt := cut_total ((hs _).mp mx) ct
  have yt := cut_total ((hs _).mp my) ct
  exact ⟨⟨fun h => yt.resolve_left (fun i => b i h),fun h => xt.resolve_left (fun i => a i h)⟩,
    ⟨fun h => yt.resolve_right (a h),fun h => xt.resolve_right (b h)⟩⟩

theorem convex_test (h : OpenTest V l r x) (k : OpenTest V l r y)
    (xt : V.sub x t) (ty : V.sub t y) : OpenTest V l r t :=
  ⟨xt _ h.1,UnderCode.lower k.2 ty⟩

theorem same_gap_window (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (mx : V.mem x S) (nx : ¬ V.mem x T) : LocalWindow V x (SameGap V T x) := by
  obtain ⟨l,r,_,win,all⟩ := op _ mx (Classical.byContradiction fun h => nx ((dif _).mpr ⟨mx,h⟩))
  refine ⟨_,_,win,?_⟩
  intro y cy h
  apply same_gap_of_free hs (fun _ m => ((dif _).mp m).1) mx ((hs _).mpr cy)
  intro t mt
  have cut := (dif _).mp mt
  exact ⟨fun xt ty => cut.2 (all _ cut.1 (convex_test win h xt ty)),
    fun yt tx => cut.2 (all _ cut.1 (convex_test h win yt tx))⟩

theorem path_local {P : V.obj → Prop} (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (h : LineOpen V S P) (mx : V.mem x S) (hit : P x) : LocalWindow V x P := by
  obtain ⟨_,_,_,win,all⟩ := h _ mx hit
  exact ⟨_,_,win,fun _ cy => all _ ((hs _).mpr cy)⟩

theorem both_windows {P R : V.obj → Prop} (cx : SignedCut V x)
    (p : LocalWindow V x P) (q : LocalWindow V x R) : LocalWindow V x (fun y => P y ∧ R y) := by
  obtain ⟨l,r,⟨ml,s,sr,ns⟩,aa⟩ := p
  obtain ⟨i,j,⟨mi,t,tj,nt⟩,bb⟩ := q
  have lower : ∃ w, V.mem w x ∧ ∀ y, SignedCut V y → V.mem w y → V.mem l y ∧ V.mem i y := by
    by_cases lt : LessQ V l i
    · exact ⟨i,mi,fun _ cy m => ⟨cut_below cy lt m,m⟩⟩
    exact ⟨l,ml,fun _ cy m => ⟨m,tick_down cy (cx.2.2.1 _ mi).1 (cx.2.2.1 _ ml).1 lt m⟩⟩
  obtain ⟨w,mw,low⟩ := lower

  have upper : ∃ c, UnderCode V x c ∧ ∀ y, SignedCut V y → UnderCode V y c →
      UnderCode V y r ∧ UnderCode V y j := by
    by_cases lt : LessQ V r j
    · exact ⟨r,⟨s,sr,ns⟩,fun _ _ h => ⟨h,h.raise lt⟩⟩
    refine ⟨j,⟨t,tj,nt⟩,fun _ _ h => ⟨?_,h⟩⟩
    obtain ⟨v,vq,nv⟩ := h
    obtain ⟨a,b,rv,rq,ab⟩ := vq
    obtain ⟨c,rc⟩ := (lessQ_iff.mp sr).2.1.rise
    have no : ¬ RatLT V.toSets c b := fun h => lt ⟨c,b,rc,rq,h⟩
    obtain ⟨i,j,_,hj,rfl⟩ := read_pos rv.valid.2.1
    obtain ⟨m,n,_,hn,rfl⟩ := read_pos rq.valid.2.1
    obtain ⟨o,p,_,hp,rfl⟩ := read_pos rc.valid.2.1
    refine ⟨_,⟨_,_,rv,rc,(frac_lt hj hp).mpr ((times_iff hn).mp ?_)⟩,nv⟩
    calc
      _ = i*n*p := by ring
      _ < m*j*p := times_lt ((frac_lt hj hn).mp ab) hp
      _ = m*p*j := by ring
      _ ≤ o*n*j := mul_le_mul_of_nonneg_right (le_of_not_gt fun bad => no ((frac_lt hp hn).mpr bad)) hj.le
      _ = _ := by ring
  obtain ⟨c,hc,h⟩ := upper
  refine ⟨_,_,⟨mw,hc⟩,?_⟩
  intro y cy win
  obtain ⟨a,b⟩ := low _ cy win.1
  obtain ⟨u,v⟩ := h _ cy win.2
  exact ⟨aa y cy ⟨a,u⟩,bb y cy ⟨b,v⟩⟩

end
end IU11122
