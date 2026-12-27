import MatchOpen
import MatchTrade

/-! Exact transport of the original open-cover price under every internal
injection of rows, including infinite permutations and empty restrictions. -/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def PairedCells (e a b : V) : Prop :=
  ∃ i j r, M.App e i j ∧ a = M.op i r ∧ b = M.op j r

namespace Model
variable {M} (h : M.Model) {I J e n m K L B F P O k : V}
include h

private theorem pair_left (fe : M.Injects e I J) (i j j' : V)
    (a : M.PairedCells e i j) (b : M.PairedCells e i j') : j = j' := by
  obtain ⟨x,y,r,xy,rfl,rfl⟩ := a
  obtain ⟨u,v,t,uv,e',rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e'
  exact h.op_inj.mpr ⟨h.app_unique fe.1 xy uv,rfl⟩

private theorem pair_right (fe : M.Injects e I J) (i i' j : V)
    (a : M.PairedCells e i j) (b : M.PairedCells e i' j) : i = i' := by
  obtain ⟨x,y,r,xy,rfl,rfl⟩ := a
  obtain ⟨u,v,t,uv,rfl,e'⟩ := b
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp e'
  exact h.op_inj.mpr ⟨fe.2 _ _ _ xy uv,rfl⟩

private theorem take_reverse (fe : M.Injects e I J) :
    ∃ A r, M.Injects r A I ∧ ∀ i j, M.App r j i ↔ M.App e i j := by
  obtain ⟨A,ha⟩ := h.sep J (fun j => ∃ i, M.App e i j) (by zf_form)
  have tot (j) (hj : M.E j A) :
      ∃ i, M.E i I ∧ M.App e i j ∧ ∀ k, M.E k I → M.App e k j → k = i := by
    obtain ⟨i,ij⟩ := ((ha _).mp hj).2
    exact ⟨i,(h.app_mem fe.1 ij).1,ij,fun _ _ kj => fe.2 _ _ _ kj ij⟩
  obtain ⟨r,fr,hr⟩ := h.function A I (fun j i => M.App e i j) (by zf_form) tot
  have rev (i j) : M.App r j i ↔ M.App e i j :=
    (hr j i).trans ⟨And.right ∘ And.right,fun e' =>
      ⟨(ha _).mpr ⟨(h.app_mem fe.1 e').2,i,e'⟩,(h.app_mem fe.1 e').1,e'⟩⟩
  exact ⟨A,r,⟨fr,fun j j' i a b =>
    h.app_unique fe.1 ((rev _ _).mp a) ((rev _ _).mp b)⟩,rev⟩

/-- Restrict a cover of the large array space to those small arrays
whose every completion is covered. The large window sees every bit
of the small window. -/
theorem cost_take_core (si : M.Sub I M.N) (sj : M.Sub J M.N)
    (fe : M.Injects e I J) (co : M.CostCover J (h.space J h.tape) k O) :
    ∃ P, M.CostCover I (h.space I h.tape) k P ∧
      ∀ x, M.E x P ↔ M.E x (h.space I h.tape) ∧
        ∀ y, M.E y (h.space J h.tape) → M.Takes e x y → M.E y O := by
  obtain ⟨P,opn,hp⟩ := h.take_core si sj fe co.1
  refine ⟨P,⟨opn,h.cheap_iff.mpr ?_⟩,hp⟩
  intro n hn K ck B hb
  obtain ⟨m,hm,nm,bd⟩ := h.take_bound sj fe hn
  obtain ⟨L,cl⟩ := h.cells_exist J m
  obtain ⟨F,hf⟩ := h.inside_exists (h.space L M.two) (h.space J h.tape) O
  have cap := h.dprice_iff.mpr (h.cheap_iff.mp co.2 _ hm _ cl _ hf)
  refine h.dprice_iff.mp (h.match_price (h.df_cells hn ck) (h.df_cells hm cl)
    (M.PairedCells e) (by unfold PairedCells; zf_form) (h.pair_left fe) (h.pair_right fe)
    (fun _ e' => ((hb _).mp e').1) ?_ cap)
  intro a b ha fb agree
  refine (hf _).mpr ⟨h.space_iff.mpr fb,?_⟩
  intro y hy by'
  obtain ⟨x,fx,xy⟩ := h.take_exists fe (h.space_iff.mp hy)
  have ma : M.Matches a x := by
    intro i r v av
    have fa := h.space_iff.mp ((hb _).mp ha).1
    have ik := (h.app_mem fa av).1
    obtain ⟨i',r',hi,ni,nr,d⟩ := (ck _).mp ik
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp d
    obtain ⟨j,hj,ij,_⟩ := fe.1.2 _ hi
    have jl := (cl (M.op j r)).mpr ⟨j,r,hj,bd _ _ ni ij,nm _ nr,rfl⟩
    obtain ⟨t,yt,tv⟩ := by' j r v ((agree _ _ ik jl ⟨i,j,r,ij,rfl,rfl⟩ v).mp av)
    exact ⟨t,(xy _ _ ij _).mpr yt,tv⟩
  exact ((hp _).mp (((hb _).mp ha).2 _ (h.space_iff.mpr fx) ma)).2 _ hy xy

/-- Every completion of a compatible finite assignment can be transferred
onto the larger array. The reverse matching treats rows outside the range
by retaining an arbitrary extension of the charged large assignment. -/
theorem cost_take_open (si : M.Sub I M.N) (sj : M.Sub J M.N)
    (fe : M.Injects e I J) (co : M.CostCover I (h.space I h.tape) k O) :
    ∃ P, M.CostCover J (h.space J h.tape) k P ∧
      ∀ y, M.E y P ↔ M.E y (h.space J h.tape) ∧ ∃ x, M.E x O ∧ M.Takes e x y := by
  obtain ⟨P,opn,hp⟩ := h.take_open si sj fe co.1
  obtain ⟨A,r,fr,rev⟩ := h.take_reverse fe
  have tr : M.Sub r (h.prod J I) := by
    intro d hd
    obtain ⟨j,i,_,hi,rfl⟩ := fr.1.1 _ hd
    exact h.op_mem.mpr ⟨(h.app_mem fe.1 ((rev i j).mp hd)).2,hi⟩
  refine ⟨P,⟨opn,h.cheap_iff.mpr ?_⟩,hp⟩
  intro m hm L cl B hb
  obtain ⟨n,hn,mn,bd⟩ := h.take_bound si fr hm
  obtain ⟨K,ck⟩ := h.cells_exist I n
  obtain ⟨F,hf⟩ := h.inside_exists (h.space K M.two) (h.space I h.tape) O
  have cap := h.dprice_iff.mpr (h.cheap_iff.mp co.2 _ hn _ ck _ hf)
  refine h.dprice_iff.mp (h.match_price (h.df_cells hm cl) (h.df_cells hn ck)
    (M.PairedCells r) (by unfold PairedCells; zf_form) (h.pair_left fr) (h.pair_right fr)
    (fun _ e' => ((hb _).mp e').1) ?_ cap)
  intro b a hB fa agree
  refine (hf _).mpr ⟨h.space_iff.mpr fa,?_⟩
  intro x hx ax
  obtain ⟨hb',cyl⟩ := (hb _).mp hB
  have fb := h.space_iff.mp hb'
  obtain ⟨y,hy,by'⟩ := h.extend_cell hm cl fb
  obtain ⟨w,fw,rw⟩ := h.read_across (fun _ _ _ => h.app_unique fr.1) tr
    (h.space_iff.mp hy) (h.space_iff.mp hx)
  have mw : M.Matches b w := by
    intro j l v bv
    by_cases e' : ∃ i, M.App r j i
    · obtain ⟨i,ji⟩ := e'
      have jl := (h.app_mem fb bv).1
      obtain ⟨j',l',_,mj,ml,d⟩ := (cl _).mp jl
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp d
      have ik := (ck (M.op i l)).mpr ⟨i,l,(h.app_mem fr.1 ji).2,bd _ _ mj ji,mn _ ml,rfl⟩
      obtain ⟨t,xt,tv⟩ := ax i l v ((agree _ _ jl ik ⟨j,i,l,ji,rfl,rfl⟩ v).mp bv)
      exact ⟨t,(rw.1 _ _ ji _).mpr xt,tv⟩
    · obtain ⟨t,yt,tv⟩ := by' _ _ _ bv
      exact ⟨t,(rw.2 _ e' _).mpr yt,tv⟩
  obtain ⟨_,x',h',t'⟩ := (hp _).mp (cyl _ (h.space_iff.mpr fw) mw)
  have tx : M.Takes e x w := fun i j ij v => (rw.1 _ _ ((rev _ _).mpr ij) v).symm
  exact h.take_unique fe (h.space_iff.mp (co.1.1 _ h')) (h.space_iff.mp hx) t' tx ▸ h'

/-- Exact equivalence on all tests of the selected rows. This uses neither
determinacy nor a prior decision theorem for the array law. -/
theorem ae_take (si : M.Sub I M.N) (sj : M.Sub J M.N) (fe : M.Injects e I J)
    {p : M.El (h.space I h.tape) → Prop} {q : M.El (h.space J h.tape) → Prop}
    (same : ∀ x y, M.Takes e x.val y.val → (p x ↔ q y)) :
    M.AE I (h.space I h.tape) p ↔ M.AE J (h.space J h.tape) q := by
  constructor
  · intro small k hk
    obtain ⟨O,co,ho⟩ := small k hk
    obtain ⟨P,cp,hp⟩ := h.cost_take_open si sj fe co
    refine ⟨P,cp,?_⟩
    intro y
    obtain ⟨x,fx,xy⟩ := h.take_exists fe (h.space_iff.mp y.property)
    let x' : M.El (h.space I h.tape) := ⟨x,h.space_iff.mpr fx⟩
    exact (ho x').imp (same x' y xy).mp (fun e' => (hp _).mpr ⟨y.property,x,e',xy⟩)
  · intro big k hk
    obtain ⟨O,co,ho⟩ := big k hk
    obtain ⟨P,cp,hp⟩ := h.cost_take_core si sj fe co
    refine ⟨P,cp,?_⟩
    intro x
    by_cases e' : p x
    · exact .inl e'
    refine .inr ((hp _).mpr ⟨x.property,?_⟩)
    intro y hy xy
    exact (ho ⟨y,hy⟩).resolve_left (fun t => e' ((same x _ xy).mpr t))

end Model
end IU872.ZF.Ops
