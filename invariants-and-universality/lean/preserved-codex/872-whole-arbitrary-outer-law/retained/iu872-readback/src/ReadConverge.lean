import ReadChain

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

theorem chain_back (f : A.Fusion K F G x u B) (ch : A.Chain K F u B x w)
    (wc : M.App w n c) (e : M.App B c (M.op n (M.op m r)))
    (hl : M.E l M.N) (nl : M.E n (M.succ l))
    (wj : M.App w l j) (a : M.App B j (M.op l (M.op k v))) (s : Band h I l k v t) :
    Band h I n m r t := by
  let p := fun l => M.E n (M.succ l) → ∀ j k v, M.App w l j →
    M.App B j (M.op l (M.op k v)) → Band h I l k v t → Band h I n m r t
  have base : ∀ j k v, M.App w n j → M.App B j (M.op n (M.op k v)) →
      Band h I n k v t → Band h I n m r t := by
    intro i k v wi b d
    obtain rfl := h.app_unique ch.fw wc wi
    obtain ⟨_,rfl,b'⟩ := f.ser.2.2 _ _ _ _ _ _ _ e b
    exact band_trans b' d
  have all : p l := by
    refine h.nat_ind p (by unfold p Band Same Enc; zf_form) ?_ ?_ hl
    · intro nz
      obtain rfl := (h.succ.mp nz).resolve_left h.empty
      exact base
    intro i hi ih ni
    rcases h.succ.mp ni with lt|eq
    · intro j k v ij b d
      obtain ⟨c',_,ic,_⟩ := ch.fw.2 _ hi
      obtain ⟨m',r',e',_⟩ := ch.stamps _ _ ic
      exact ih lt _ _ _ ic e' (band_back (A.stamp_move f.ser e' b (ch.links _ _ _ ic ij)) d)
    · subst n
      exact base
  exact all nl _ _ _ wj a s

theorem chain_limit (x : X) (f : A.Fusion K F G x.val u B) (ch : A.Chain K F u B x.val w) :
    ∃ t, M.E t K ∧ ∀ n c m r, M.App w n c →
      M.App B c (M.op n (M.op m r)) → Band h I n m r t := by
  obtain ⟨H,_,e⟩ := h.graph M.N K (fun n v => ∃ c m r, M.App w n c ∧
    M.App B c (M.op n (M.op m r)) ∧ Band h I n m r v) (by unfold Band Same Enc; zf_form)
  have ex (n) (hn : M.E n M.N) : ∃ v, M.App H n v := by
    obtain ⟨c,_,wc,_⟩ := ch.fw.2 _ hn
    obtain ⟨m,r,a,_,win⟩ := ch.stamps _ _ wc
    obtain ⟨_,v,vk,b,_⟩ := h.fiber_point ((A.high_code _ _ _ _ _ x).mp win)
    exact ⟨v,(e _ _).mpr ⟨hn,vk,c,m,r,wc,a,b⟩⟩
  obtain ⟨t,ht,late⟩ := h.dyadic_compact_tape H
    (fun _ _ a => f.rd.closed.1 _ ((e _ _).mp a).2.1) ex
  have tk : M.E t K := by
    apply Classical.byContradiction
    intro no
    obtain ⟨n,hn,out⟩ := f.rd.closed.2 t ht no
    obtain ⟨_,v,_,_,a,s⟩ := late _ hn _ hn
    have vk := ((e _ _).mp a).2.1
    exact out v (f.rd.closed.1 _ vk) s vk
  refine ⟨t,tk,?_⟩
  intro n c m r wc b
  have hn := (h.app_mem ch.fw wc).1
  have often (k) (hk : M.E k M.N) : ∃ v, Band h I n m r v ∧ M.Same k t v := by
    obtain ⟨l,v,hl,sl,a,s⟩ := late k hk _ (h.ind.2 _ hn)
    obtain ⟨_,_,j,i,y,wj,by',d⟩ := (e _ _).mp a
    exact ⟨v,A.chain_back f ch wc b hl (h.succ.mpr (.inl (sl _ h.ord_next))) wj by' d,s⟩
  constructor
  · obtain ⟨v,d,s⟩ := often _ (f.ser.2.1 _ _ _ _ b).2.2.1
    exact same_join d.1 (same_flip s)
  · intro i hi ii j k enc v
    have hk := ((h.pairTable_spec _ _ _).mp enc).2.2.1
    obtain ⟨y,d,s⟩ := often _ (h.ind.2 _ hk)
    exact (d.2 i hi ii j k enc v).trans (s _ h.ord_next v).symm

theorem band_draw (d : h.Degrees D q L)
    (b : Band h I n m r t) {y : V} (rx : A.CoinDraw r x) (ty : A.CoinDraw t y) :
    M.Same n x y := by
  obtain ⟨w,hw,rw,wx⟩ := rx
  obtain ⟨z,hz,tz,zy⟩ := ty
  have fx := h.space_iff.mp (h.app_mem A.draws wx).2
  have fy := h.space_iff.mp (h.app_mem A.draws zy).2
  intro i hi v
  by_cases ii : M.E i I
  · obtain ⟨p,hp,ip,_⟩ := (h.space_iff.mp hw).2 _ ii
    obtain ⟨p',hp',ip',_⟩ := (h.space_iff.mp hz).2 _ ii
    have eq : p = p' := by
      apply h.fun_ext (h.space_iff.mp hp) (h.space_iff.mp hp')
      intro j hj a ja
      obtain ⟨k,_,enc,_⟩ := h.pair_table_total (A.subset _ ii) hj
      exact (tz i ii p' ip' j k enc a).mpr ((b.2 i hi ii j k enc a).mp
        ((rw i ii p ip j k enc a).mp ja))
    subst p'
    obtain ⟨a,_,ia,_⟩ := A.param.2 _ ii
    obtain ⟨l,_,il,un⟩ := fx.2 _ ii
    obtain ⟨k,_,ik,uk⟩ := fy.2 _ ii
    obtain ⟨s,fl,sl⟩ := ((A.draw_iff _ _).mp wx).2.2 i ii _ _ _ ia ip il
    obtain ⟨g,fg,gk⟩ := ((A.draw_iff _ _).mp zy).2.2 i ii _ _ _ ia ip' ik
    obtain rfl := h.flat_unique (h.tape_sub _ (h.app_mem d.cover.1 sl).1)
      (h.tape_sub _ (h.app_mem d.cover.1 gk).1) fl fg
    obtain rfl := h.app_unique d.cover.1 sl gk
    exact ⟨fun e => (un _ e).symm ▸ ik,fun e => (uk _ e).symm ▸ il⟩
  exact ⟨fun e => (ii (h.app_mem fx e).1).elim,fun e => (ii (h.app_mem fy e).1).elim⟩

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t n m r l c B H W Y Z : V}
local notation "X" => z.ops.El (z.model.space I D)

end ZFAD
end
end IU872.ZF

