import DyadicAE
import Statement872

/-!
Coordinate projections of internal arrays. For the universal image of
an open set, compactness is applied to the whole relation of possible
counterexamples. It never needs a sequence of chosen counterexamples.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def Takes (e x y : V) := ∀ i j, M.App e i j → ∀ v, M.App x i v ↔ M.App y j v

namespace Model
variable {M} (h : M.Model) {I J e O X x x' y n m : V}
set_option maxHeartbeats 3000000

include h in
theorem take_exists (fe : M.Injects e I J) (fy : M.IsFun y J X) :
    ∃ x, M.IsFun x I X ∧ M.Takes e x y := by
  let p := fun i v => ∃ j, M.App e i j ∧ M.App y j v
  have tot (i) (hi : M.E i I) : ∃ v, M.E v X ∧ p i v ∧
      ∀ w, M.E w X → p i w → w = v := by
    obtain ⟨j,hj,a,u⟩ := fe.1.2 _ hi
    obtain ⟨v,hv,b,r⟩ := fy.2 _ hj
    exact ⟨v,hv,⟨j,a,b⟩,fun _ _ ⟨_,a',b'⟩ => r _ (u _ a' ▸ b')⟩
  obtain ⟨x,fx,ex⟩ := h.function I X p (by unfold p; zf_form) tot
  refine ⟨x,fx,?_⟩
  intro i j a v
  rw [ex]
  constructor
  · rintro ⟨_,_,k,b,c⟩
    exact h.app_unique fe.1 b a ▸ c
  · exact fun b => ⟨(h.app_mem fe.1 a).1,(h.app_mem fy b).2,j,a,b⟩

include h in
theorem take_unique (fe : M.Injects e I J) (fx : M.IsFun x I X) (fx' : M.IsFun x' I X)
    (a : M.Takes e x y) (b : M.Takes e x' y) : x = x' := by
  apply h.fun_ext fx fx'
  intro i hi v xv
  obtain ⟨j,_,ij,_⟩ := fe.1.2 _ hi
  exact (b _ _ ij _).mpr ((a _ _ ij _).mp xv)

include h in
theorem take_max (hn : M.E n M.N) (hm : M.E m M.N) :
    ∃ b, M.E b M.N ∧ M.Sub n b ∧ M.Sub m b := by
  rcases h.compare_nat hn hm with e|e
  · exact ⟨m,hm,(h.nat_props hm).2 n e,fun _ a => a⟩
  · rcases h.succ.mp e with e|rfl
    · exact ⟨n,hn,fun _ a => a,(h.nat_props hn).2 m e⟩
    · exact ⟨_,hm,fun _ a => a,fun _ a => a⟩

include h in
/-- A single square in the full array records any prescribed square of
the coordinate projection, even when its indices are scattered. -/
theorem take_bound (sj : M.Sub J M.N) (fe : M.Injects e I J) {n : V} (hn : M.E n M.N) :
    ∃ m, M.E m M.N ∧ M.Sub n m ∧ ∀ i j, M.E i n → M.App e i j → M.E j m := by
  let p := fun n => ∃ m, M.E m M.N ∧ M.Sub n m ∧ ∀ i j, M.E i n → M.App e i j → M.E j m
  refine h.nat_ind p (by unfold p Sub; zf_form)
    ⟨_,h.ind.1,fun _ a => a,fun _ _ a => (h.empty a).elim⟩ ?_ hn
  rintro n hn ⟨m,hm,_,r⟩
  obtain ⟨b,hb,nb,mb⟩ := h.take_max (h.ind.2 _ hn) hm
  by_cases a : M.E n I
  · obtain ⟨j,hj,_,uj⟩ := fe.1.2 _ a
    obtain ⟨c,hc,bc,jc⟩ := h.take_max hb (h.ind.2 _ (sj _ hj))
    refine ⟨c,hc,fun _ s => bc _ (nb _ s),?_⟩
    intro i k hi ik
    rcases h.succ.mp hi with hi|rfl
    · exact bc _ (mb _ (r _ _ hi ik))
    · exact jc _ (h.succ.mpr (.inr (uj _ ik)))
  · refine ⟨b,hb,nb,?_⟩
    intro i k hi ik
    rcases h.succ.mp hi with hi|rfl
    · exact mb _ (r _ _ hi ik)
    · exact (a (h.app_mem fe.1 ik).1).elim

def TakeNear (M : Ops V) (I n x y : V) :=
  ∀ i j, M.E i I → M.E i n → M.E j n →
    ∀ t u, M.App x i t → M.App y i u → ∀ v, M.App t j v ↔ M.App u j v

theorem take_neighborhood (opn : M.SquareOpen I (h.space I h.tape) O)
    (xo : M.E x O) :
    ∃ n, M.E n M.N ∧ ∀ y, M.E y (h.space I h.tape) → TakeNear M I n x y → M.E y O := by
  obtain ⟨n,K,f,hn,hk,ff,fx,into⟩ := opn.2 _ xo
  refine ⟨n,hn,?_⟩
  intro y hy near
  apply into y hy
  intro i j v a
  obtain ⟨i',j',hi,ni,nj,eq⟩ := (hk _).mp (h.app_mem ff a).1
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
  obtain ⟨t,xt,tv⟩ := fx i j v a
  obtain ⟨u,_,yu,_⟩ := (h.space_iff.mp hy).2 i hi
  exact ⟨u,yu,(near _ _ hi ni nj _ _ xt yu v).mp tv⟩

theorem take_window (sub : M.Sub I M.N) (hx : M.E x (h.space I h.tape))
    (hn : M.E n M.N) :
    ∃ K f, M.Cells I n K ∧ M.IsFun f K M.two ∧ M.Matches f x ∧
      ∀ y, M.E y (h.space I h.tape) → M.Matches f y → TakeNear M I n x y := by
  obtain ⟨K,hk⟩ := h.cells_exist I n
  let p := fun c v => ∃ i j t, c = M.op i j ∧ M.E i M.N ∧ M.App x i t ∧ M.App t j v
  have fx := h.space_iff.mp hx
  have tot (c) (hc : M.E c K) : ∃ v, M.E v M.two ∧ p c v ∧
      ∀ w, M.E w M.two → p c w → w = v := by
    obtain ⟨i,j,hi,_,nj,rfl⟩ := (hk _).mp hc
    obtain ⟨t,ht,xt,ut⟩ := fx.2 _ hi
    obtain ⟨v,hv,tv,uv⟩ := (h.space_iff.mp ht).2 _ ((h.nat_props hn).1 _ nj)
    refine ⟨v,hv,⟨i,j,t,rfl,sub i hi,xt,tv⟩,?_⟩
    rintro w _ ⟨a,b,s,e,_,xs,sw⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact uv _ (ut _ xs ▸ sw)
  obtain ⟨f,ff,ef⟩ := h.function K M.two p (by unfold p; zf_form) tot
  have a : M.Matches f x := by
    intro i j v fv
    obtain ⟨_,_,k,l,t,e,_,xt,tv⟩ := (ef _ _).mp fv
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    exact ⟨t,xt,tv⟩
  refine ⟨K,f,hk,ff,a,?_⟩
  intro y hy b i j hi ni nj t u xt yu v
  have fy := h.space_iff.mp hy
  obtain ⟨w,_,fw,_⟩ := ff.2 _ ((hk _).mpr ⟨i,j,hi,ni,nj,rfl⟩)
  obtain ⟨t',xt',tw⟩ := a i j w fw
  obtain ⟨u',yu',uw⟩ := b i j w fw
  obtain rfl := h.app_unique fx xt' xt
  obtain rfl := h.app_unique fy yu' yu
  exact ⟨fun tv => h.app_unique (h.space_iff.mp (h.app_mem fx xt).2) tw tv ▸ uw,
    fun uv => h.app_unique (h.space_iff.mp (h.app_mem fy yu).2) uw uv ▸ tw⟩

/-- The inverse image of a square-open set under the array projection. -/
theorem take_open (_si : M.Sub I M.N) (sj : M.Sub J M.N) (fe : M.Injects e I J)
    (opn : M.SquareOpen I (h.space I h.tape) O) :
    ∃ P, M.SquareOpen J (h.space J h.tape) P ∧
      ∀ y, M.E y P ↔ M.E y (h.space J h.tape) ∧ ∃ x, M.E x O ∧ M.Takes e x y := by
  obtain ⟨P,r⟩ := h.sep (h.space J h.tape) (fun y => ∃ x, M.E x O ∧ M.Takes e x y)
    (by unfold Takes; zf_form)
  refine ⟨P,⟨fun _ a => ((r _).mp a).1,?_⟩,r⟩
  intro y yp
  obtain ⟨hy,x,xo,xy⟩ := (r _).mp yp
  obtain ⟨n,hn,inside⟩ := h.take_neighborhood opn xo
  obtain ⟨m,hm,nm,bound⟩ := h.take_bound sj fe hn
  obtain ⟨K,f,hk,ff,fy,near⟩ := h.take_window sj hy hm
  refine ⟨m,K,f,hm,hk,ff,fy,?_⟩
  intro w hw fw
  obtain ⟨u,fu,uw⟩ := h.take_exists fe (h.space_iff.mp hw)
  refine (r _).mpr ⟨hw,u,inside _ (h.space_iff.mpr fu) ?_,uw⟩
  intro i k hi ni nk t s xt us
  obtain ⟨j,hj,ij,_⟩ := fe.1.2 _ hi
  exact near _ hw fw _ _ hj (bound _ _ ni ij) (nm _ nk) t s
    ((xy _ _ ij _).mp xt) ((uw _ _ ij _).mp us)

private theorem take_core_near (si : M.Sub I M.N) (sj : M.Sub J M.N)
    (fe : M.Injects e I J) (opn : M.SquareOpen J (h.space J h.tape) O)
    (hx : M.E x (h.space I h.tape))
    (whole : ∀ y, M.E y (h.space J h.tape) → M.Takes e x y → M.E y O) :
    ∃ n, M.E n M.N ∧ ∀ u, M.E u (h.space I h.tape) → TakeNear M I n x u →
      ∀ w, M.E w (h.space J h.tape) → M.Takes e u w → M.E w O := by
  apply Classical.byContradiction
  intro fail
  let Q := fun n w => ¬ M.E w O ∧ ∃ u, M.E u (h.space I h.tape) ∧
    TakeNear M I n x u ∧ M.Takes e u w
  have often (n) (hn : M.E n M.N) : ∃ w, M.E w (h.space J h.tape) ∧ Q n w := by
    apply Classical.byContradiction
    intro no
    refine fail ⟨n,hn,?_⟩
    intro u hu near w hw uw
    exact Classical.byContradiction (fun wo => no ⟨w,hw,wo,u,hu,near,uw⟩)
  obtain ⟨y,hy,late⟩ := h.dyadic_compact sj Q (by unfold Q TakeNear Takes; zf_form) often
  have fx := h.space_iff.mp hx
  have fy := h.space_iff.mp hy
  have xy : M.Takes e x y := by
    intro i j ij
    obtain ⟨hi,hj⟩ := h.app_mem fe.1 ij
    obtain ⟨t,ht,xt,_⟩ := fx.2 _ hi
    obtain ⟨s,hs,ys,_⟩ := fy.2 _ hj
    have eq : t = s := by
      apply h.fun_ext (h.space_iff.mp ht) (h.space_iff.mp hs)
      intro k hk v tv
      obtain ⟨a,ha,ia,ja⟩ := h.take_max (h.ind.2 _ (si _ hi)) (h.ind.2 _ (sj _ hj))
      obtain ⟨b,hb,ab,kb⟩ := h.take_max ha (h.ind.2 _ hk)
      have ib := ab i (ia i h.ord_next)
      have jb := ab j (ja j h.ord_next)
      have kk := kb k h.ord_next
      obtain ⟨m,w,_,bm,_,⟨_,u,hu,near,uw⟩,close⟩ := late b hb
      obtain ⟨r,_,ur,_⟩ := (h.space_iff.mp hu).2 _ hi
      have wr := (uw _ _ ij _).mp ur
      have rv := (near _ _ hi (bm i ib) (bm k kk) _ _ xt ur _).mp tv
      exact (close _ _ hj jb kk _ _ ys wr _).mpr rv
    subst s
    intro v
    exact ⟨fun a => h.app_unique fx xt a ▸ ys,fun a => h.app_unique fy ys a ▸ xt⟩
  obtain ⟨n,hn,inside⟩ := h.take_neighborhood opn (whole _ hy xy)
  obtain ⟨_,w,_,_,hw,⟨wo,_⟩,close⟩ := late n hn
  exact wo (inside w hw close)

/-- The set of projected arrays whose entire fiber belongs to O is open.
Compactness ensures a single window suffices for every extension. -/
theorem take_core (si : M.Sub I M.N) (sj : M.Sub J M.N) (fe : M.Injects e I J)
    (opn : M.SquareOpen J (h.space J h.tape) O) :
    ∃ P, M.SquareOpen I (h.space I h.tape) P ∧
      ∀ x, M.E x P ↔ M.E x (h.space I h.tape) ∧
        ∀ y, M.E y (h.space J h.tape) → M.Takes e x y → M.E y O := by
  obtain ⟨P,r⟩ := h.sep (h.space I h.tape)
    (fun x => ∀ y, M.E y (h.space J h.tape) → M.Takes e x y → M.E y O)
    (by unfold Takes; zf_form)
  refine ⟨P,⟨fun _ a => ((r _).mp a).1,?_⟩,r⟩
  intro x xp
  obtain ⟨hx,whole⟩ := (r _).mp xp
  obtain ⟨n,hn,inside⟩ := h.take_core_near si sj fe opn hx whole
  obtain ⟨K,f,hk,ff,fx,near⟩ := h.take_window si hx hn
  exact ⟨n,K,f,hn,hk,ff,fx,fun u hu fu => (r _).mpr ⟨hu,inside u hu (near _ hu fu)⟩⟩

end Model
end IU872.ZF.Ops
