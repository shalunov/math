import MatchOpen
import MatchSplit

/-!
Sections of square-open covers. Compactness on the entire array gives
a single window at which all cylinders in a fixed bank are certified.
No simultaneous selection of points or of counting injections is used.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I J K O x P l n B C : V}

set_option maxHeartbeats 3000000

/-- The section over x, as a set obtained by separation. An internal patch
supplies the full array at which to read a neighborhood of a point. -/
private theorem section_open (sj : M.Sub J M.N) (sub : M.Sub I J) (diff : M.Diff J I K)
    (opn : M.SquareOpen J (h.space J h.tape) O) (hx : M.E x (h.space I h.tape)) :
    ∃ P, M.SquareOpen K (h.space K h.tape) P ∧
      ∀ y, M.E y P ↔ M.E y (h.space K h.tape) ∧
        ∀ w, M.E w (h.space J h.tape) → M.Sub x w → M.Sub y w → M.E w O := by
  let q := fun y => ∀ w, M.E w (h.space J h.tape) → M.Sub x w → M.Sub y w → M.E w O
  obtain ⟨P,r⟩ := h.sep (h.space K h.tape) q (by unfold q Sub; zf_form)
  refine ⟨P,⟨fun _ a => ((r _).mp a).1,?_⟩,r⟩
  intro y yp
  obtain ⟨hy,whole⟩ := (r _).mp yp
  have fx := h.space_iff.mp hx
  have fy := h.space_iff.mp hy
  obtain ⟨z,fz,xz,yz⟩ := h.dyadic_patch sub diff fx fy
  obtain ⟨n,hn,inside⟩ := h.take_neighborhood opn (whole _ (h.space_iff.mpr fz) xz yz)
  have sk : M.Sub K M.N := fun i e => sj i ((diff i).mp e).1
  obtain ⟨A,a,ha,fa,ay,near⟩ := h.take_window sk hy hn
  refine ⟨n,A,a,hn,ha,fa,ay,?_⟩
  intro u hu au
  refine (r _).mpr ⟨hu,?_⟩
  intro w hw xw uw
  have fw := h.space_iff.mp hw
  apply inside _ hw
  intro i j hi ni nj t s zt ws v
  by_cases ik : M.E i I
  · obtain ⟨b,_,xb,_⟩ := fx.2 _ ik
    have tb := h.app_unique fz zt (xz _ xb : M.App z i b)
    have sb := h.app_unique fw ws (xw _ xb : M.App w i b)
    rw [tb,sb]
  · have ki := (diff _).mpr ⟨hi,ik⟩
    obtain ⟨b,_,yb,_⟩ := fy.2 _ ki
    obtain ⟨c,_,uc,_⟩ := (h.space_iff.mp hu).2 _ ki
    have tb := h.app_unique fz zt (yz _ yb : M.App z i b)
    have sc := h.app_unique fw ws (uw _ uc : M.App w i c)
    rw [tb,sc]
    exact near u hu au _ _ ki ni nj b c yb uc v

/-- A limit of full arrays that agree with x on longer windows necessarily
extends x. Both the row index and the bit index must fit in the window. -/
private theorem section_limit {z : V} (sj : M.Sub J M.N) (sub : M.Sub I J)
    (hx : M.E x (h.space I h.tape)) (hz : M.E z (h.space J h.tape))
    (late : ∀ n, M.E n M.N → ∃ w, M.E w (h.space J h.tape) ∧
      TakeNear M I n x w ∧ TakeNear M J n z w) : M.Sub x z := by
  have fx := h.space_iff.mp hx
  have fz := h.space_iff.mp hz
  intro d hd
  obtain ⟨i,t,hi,ht,rfl⟩ := fx.1 _ hd
  obtain ⟨u,hu,zu,_⟩ := fz.2 _ (sub _ hi)
  have eq : t = u := by
    apply h.fun_ext (h.space_iff.mp ht) (h.space_iff.mp hu)
    intro j hj v tv
    obtain ⟨n,hn,ib,jb⟩ := h.take_max (h.ind.2 _ (sj _ (sub _ hi))) (h.ind.2 _ hj)
    obtain ⟨w,hw,xw,zw⟩ := late _ hn
    obtain ⟨s,_,ws,_⟩ := (h.space_iff.mp hw).2 _ (sub _ hi)
    have ni := ib i h.ord_next
    have nj := jb j h.ord_next
    have sv := (xw _ _ hi ni nj t s hd ws _).mp tv
    exact (zw _ _ (sub _ hi) ni nj _ _ zu ws _).mpr sv
  exact eq.symm ▸ zu

/-- A fixed assignment from the bank matches the restriction of a nearby
array if it matches the approximating full array. -/
private theorem section_restrict {z w y b : V} (diff : M.Diff J I K)
    (cells : M.Cells K n B) (fb : M.IsFun b B M.two)
    (fy : M.IsFun y K h.tape) (yz : M.Sub y z) (bw : M.Matches b w)
    (close : TakeNear M J n z w) : M.Matches b y := by
  intro i j v bv
  obtain ⟨i',j',hi,ni,nj,e⟩ := (cells _).mp (h.app_mem fb bv).1
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
  obtain ⟨t,_,yt,_⟩ := fy.2 _ hi
  obtain ⟨u,wu,uv⟩ := bw i j v bv
  exact ⟨t,yt,(close _ _ ((diff _).mp hi).1 ni nj t u (yz _ yt) wu v).mpr uv⟩

/-- One common scale in the fixed rows certifies every assignment in C.
Otherwise compactness gives a bad full array extending x whose restriction
to K lies in a certified cylinder. -/
private theorem section_near (sj : M.Sub J M.N) (sub : M.Sub I J) (diff : M.Diff J I K)
    (opn : M.SquareOpen J (h.space J h.tape) O) (hx : M.E x (h.space I h.tape))
    (whole : ∀ y, M.E y P → ∀ w, M.E w (h.space J h.tape) → M.Sub x w → M.Sub y w → M.E w O)
    (hn : M.E n M.N) (cells : M.Cells K n B)
    (bank : M.Inside (h.space B M.two) (h.space K h.tape) P C) :
    ∃ m, M.E m M.N ∧ M.Sub n m ∧
      ∀ w, M.E w (h.space J h.tape) → TakeNear M I m x w →
        ∀ b, M.E b C → M.Matches b w → M.E w O := by
  apply Classical.byContradiction
  intro fail
  let Q := fun m w => ¬ M.E w O ∧ TakeNear M I m x w ∧ ∃ b, M.E b C ∧ M.Matches b w
  have often (i) (hi : M.E i M.N) : ∃ w, M.E w (h.space J h.tape) ∧ Q i w := by
    obtain ⟨m,hm,nm,im⟩ := h.take_max hn hi
    apply Classical.byContradiction
    intro no
    refine fail ⟨m,hm,nm,?_⟩
    intro w hw near b bc bw
    apply Classical.byContradiction
    intro bad
    exact no ⟨w,hw,bad,fun _ _ a ni nj => near _ _ a (im _ ni) (im _ nj),b,bc,bw⟩
  obtain ⟨z,hz,late⟩ :=
    h.dyadic_compact sj Q (by unfold Q TakeNear Matches; zf_form) often
  have xz : M.Sub x z := by
    apply h.section_limit sj sub hx hz
    intro i hi
    obtain ⟨_,w,_,im,hw,⟨_,near,_⟩,close⟩ := late i hi
    exact ⟨w,hw,fun _ _ a ni nj => near _ _ a (im _ ni) (im _ nj),close⟩
  have kj : M.Sub K J := fun _ e => ((diff _).mp e).1
  obtain ⟨y,fy,yz⟩ := h.dyadic_restrict kj (h.space_iff.mp hz)
  obtain ⟨_,w,_,_,_,⟨_,_,b,bc,bw⟩,close⟩ := late n hn
  obtain ⟨hb,inside⟩ := (bank _).mp bc
  have by' := h.section_restrict diff cells (h.space_iff.mp hb) fy yz bw close
  have yp := inside _ (h.space_iff.mpr fy) by'
  have zo := whole _ yp _ hz xz yz
  obtain ⟨i,hi,v⟩ := h.take_neighborhood opn zo
  obtain ⟨_,u,_,_,hu,⟨bad,_⟩,c⟩ := late _ hi
  exact bad (v u hu c)

/-- Matching the window of x on the I rows of a full array gives the
same approximation to x as matching it on the actual restriction. -/
private theorem section_window {m : V} (sj : M.Sub J M.N) (sub : M.Sub I J)
    (hx : M.E x (h.space I h.tape)) (hm : M.E m M.N) :
    ∃ A a, M.Cells I m A ∧ M.IsFun a A M.two ∧ M.Matches a x ∧
      ∀ w, M.E w (h.space J h.tape) → M.Matches a w → TakeNear M I m x w := by
  obtain ⟨A,a,c,fa,ax,near⟩ := h.take_window (fun i e => sj _ (sub i e)) hx hm
  refine ⟨A,a,c,fa,ax,?_⟩
  intro w hw aw
  have fw := h.space_iff.mp hw
  obtain ⟨u,fu,uw⟩ := h.dyadic_restrict sub fw
  have au : M.Matches a u := by
    intro i j v av
    obtain ⟨i',j',hi,_,_,e⟩ := (c _).mp (h.app_mem fa av).1
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    obtain ⟨t,wt,tv⟩ := aw i j v av
    obtain ⟨s,_,us,_⟩ := fu.2 _ hi
    obtain rfl := h.app_unique fw wt (uw _ us : M.App w i s)
    exact ⟨_,us,tv⟩
  intro i j hi ni nj t s xt ws
  obtain ⟨r,_,ur,_⟩ := fu.2 _ hi
  obtain rfl := h.app_unique fw ws (uw _ ur : M.App w i r)
  exact near _ (h.space_iff.mpr fu) au _ _ hi ni nj _ _ xt ur

/-- A price bound on all finite conditional banks over x yields a cover
of the entire open section at exactly the same price. -/
theorem good_section {I J K O l x : V} (sj : M.Sub J M.N) (sub : M.Sub I J)
    (diff : M.Diff J I K) (opn : M.SquareOpen J (h.space J h.tape) O)
    (hx : M.E x (h.space I h.tape))
    (good : ∀ n A B a C, M.E n M.N → M.Cells I n A → M.Cells K n B →
      M.IsFun a A M.two → M.Matches a x →
      (∀ b, M.E b C ↔ M.E b (h.space B M.two) ∧
        ∀ w, M.E w (h.space J h.tape) → M.Matches a w → M.Matches b w → M.E w O) →
      M.DPrice l C (h.space B M.two)) :
    ∃ P, M.CostCover K (h.space K h.tape) l P ∧ ∀ y, M.E y (h.space K h.tape) →
      ∀ w, M.E w (h.space J h.tape) → M.Sub x w → M.Sub y w → M.E w O → M.E y P := by
  obtain ⟨P,hp,r⟩ := h.section_open sj sub diff opn hx
  refine ⟨P,⟨hp,h.cheap_iff.mpr ?_⟩,?_⟩
  · intro n hn B cells C bank
    obtain ⟨m,hm,nm,cert⟩ := h.section_near sj sub diff opn hx
      (fun _ e => ((r _).mp e).2) hn cells bank
    obtain ⟨A,a,ca,fa,ax,near⟩ := h.section_window sj sub hx hm
    obtain ⟨D,cd⟩ := h.cells_exist K m
    obtain ⟨F,s⟩ := h.sep (h.space D M.two)
      (fun b => ∀ w, M.E w (h.space J h.tape) → M.Matches a w → M.Matches b w → M.E w O)
      (by unfold Matches; zf_form)
    have price := good m A D a F hm ca cd fa ax s
    have bd : M.Sub B D := by
      intro z hz
      obtain ⟨i,j,hi,ni,nj,e⟩ := (cells _).mp hz
      exact (cd _).mpr ⟨i,j,hi,nm _ ni,nm _ nj,e⟩
    refine h.dyadic_pullback (h.df_cells hn cells) (h.df_cells hm cd) bd
      (fun _ e => ((bank _).mp e).1) ?_ price
    intro b d bc fd bsub
    refine (s _).mpr ⟨h.space_iff.mpr fd,?_⟩
    intro w hw aw dw
    exact cert w hw (near w hw aw) b bc (fun i j v a => dw i j v (bsub _ a))
  · intro y hy w hw xw yw wo
    refine (r _).mpr ⟨hy,?_⟩
    intro v hv xv yv
    have eq := h.split_eq diff (h.space_iff.mp hx) (h.space_iff.mp hy)
      (h.space_iff.mp hw) (h.space_iff.mp hv) xw yw xv yv
    exact eq ▸ wo

end IU872.ZF.Ops.Model
