import ReadStep

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t u w n m i j c k l b W Y Z B P H U C : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

def Stamped (K F u B x n c : V) :=
  ∃ m r, M.App B c (M.op n (M.op m r)) ∧ Safe h I K F u n m r ∧ A.HighCode K n n m r x

def Links (h : M.Model) (I B c j : V) :=
  ∃ n m r l t, M.App B c (M.op n (M.op m r)) ∧
    M.App B j (M.op (M.succ n) (M.op l t)) ∧ Refines h I n m r l t

theorem stamp_table (K F u B x : V) : ∃ H, ∀ n c, M.App H n c ↔
    M.E n M.N ∧ M.E c M.N ∧ A.Stamped K F u B x n c := by
  obtain ⟨H,_,e⟩ := h.graph M.N M.N (A.Stamped K F u B x)
    (by unfold Stamped Safe Rejects RowBits HighCode Hybrid Reach Band CoinDraw Read Same Enc; zf_form)
  exact ⟨H,e⟩

theorem stamp_zero (x : X) (f : A.Fusion K F G x.val u B) :
    ∃ c, M.E c M.N ∧ A.Stamped K F u B x.val M.zero c := by
  obtain ⟨_,r,rk,rx⟩ := h.fiber_point f.rd.full
  obtain ⟨c,hc,e⟩ := f.ser.1 _ _ _ h.ind.1 h.ind.1 (f.rd.closed.1 _ rk)
    ⟨_,rx,fun _ i => (h.empty i).elim⟩
  refine ⟨c,hc,M.zero,r,e,fun _ _ _ _ a => (h.empty a).elim,
    (A.high_code _ _ _ _ _ x).mpr ?_⟩
  apply h.row_ae_mono f.rd.full
  rintro y ⟨t,tk,ty⟩
  have eq : h.hybrid M.zero x (A.draws.eval y) = A.draws.eval y := by
    apply Eq.symm
    apply (h.hybrid_eq _ _ _ _).mp
    intro i v
    simp [show ¬ M.E i M.zero from h.empty]
  exact ⟨t,tk,⟨fun _ i => (h.empty i).elim,fun _ i => (h.empty i).elim⟩,
    Eq.mp (congrArg (fun v : X => A.CoinDraw t v.val) eq.symm) ty⟩

theorem stamp_move (ser : A.Serial x B)
    (a : M.App B c (M.op n (M.op m r))) (b : M.App B i (M.op (M.succ n) (M.op l t)))
    (ln : Links h I B c i) : Refines h I n m r l t := by
  obtain ⟨_,_,_,_,_,a',b',ml,d⟩ := ln
  obtain ⟨rfl,rfl,e⟩ := ser.2.2 _ _ _ _ _ _ _ a a'
  obtain ⟨_,rfl,f⟩ := ser.2.2 _ _ _ _ _ _ _ b' b
  exact ⟨ml,band_back ⟨ml,band_trans e d⟩ f⟩

structure Chain (K F u B x w : V) : Prop where
  fw : M.IsFun w M.N M.N
  stamps : ∀ n c, M.App w n c → A.Stamped K F u B x n c
  links : ∀ n c j, M.App w n c → M.App w (M.succ n) j → Links h I B c j

theorem chain_make (x : X) (f : A.Fusion K F G x.val u B)
    (step : ∀ n c, A.Stamped K F u B x.val n c →
      ∃ j, M.E j M.N ∧ A.Stamped K F u B x.val (M.succ n) j ∧ Links h I B c j) :
    ∃ w, A.Chain K F u B x.val w := by
  obtain ⟨H,eh⟩ := A.stamp_table K F u B x.val
  let p := fun c j => ∀ n, M.App H n c → M.App H (M.succ n) j ∧ Links h I B c j
  have tot (c) (_ : M.E c M.N) : ∃ j, M.E j M.N ∧ p c j := by
    by_cases ex : ∃ n, M.App H n c
    · obtain ⟨n,nc⟩ := ex
      obtain ⟨hn,_,s⟩ := (eh _ _).mp nc
      obtain ⟨j,hj,a,d⟩ := step n c s
      refine ⟨j,hj,?_⟩
      intro m mc
      obtain ⟨_,_,e,_⟩ := s
      obtain ⟨_,_,_,_,e',_⟩ := (eh _ _).mp mc
      obtain rfl := (f.ser.2.2 _ _ _ _ _ _ _ e e').1
      exact ⟨(eh _ _).mpr ⟨h.ind.2 _ hn,hj,a⟩,d⟩
    exact ⟨_,h.ind.1,fun _ a => (ex ⟨_,a⟩).elim⟩
  obtain ⟨L,fl,el⟩ := h.least_map M.N p (by unfold p Links Refines Band Sub Same Enc; zf_form) tot
  obtain ⟨c,hc,sc⟩ := A.stamp_zero x f
  obtain ⟨w,fw,ew⟩ := h.function M.N M.N (M.Iterate L c) (by unfold Iterate; zf_form) (by
    intro n hn
    obtain ⟨i,hi,a⟩ := h.iter_total fl hc hn
    exact ⟨i,hi,a,fun _ _ e => h.iter_unique fl hn e a⟩)
  have rise (n i j) (a : M.App w n i) (b : M.App w (M.succ n) j) :
      M.App H n i → M.App H (M.succ n) j ∧ Links h I B i j := by
    obtain ⟨hn,hi,t⟩ := (ew _ _).mp a
    obtain ⟨l,hl,g,_⟩ := fl.2 _ hi
    obtain rfl := h.app_unique fw b ((ew _ _).mpr ⟨h.ind.2 _ hn,hl,h.iter_step fl hn t g⟩)
    exact (el _ _ g).1 n
  have ok (n i) (a : M.App w n i) : M.App H n i := by
    have all : ∀ j, M.App w n j → M.App H n j := by
      refine h.nat_ind (fun n => ∀ j, M.App w n j → M.App H n j) (by zf_form) ?_ ?_
        (h.app_mem fw a).1
      · intro j zj
        obtain rfl := h.app_unique fw zj ((ew _ _).mpr ⟨h.ind.1,hc,h.iter_zero L hc⟩)
        exact (eh _ _).mpr ⟨h.ind.1,hc,sc⟩
      intro m hm ih j mj
      obtain ⟨i,_,mi,_⟩ := fw.2 _ hm
      exact (rise m i j mi mj (ih _ mi)).1
    exact all _ a
  exact ⟨w,fw,fun _ _ a => ((eh _ _).mp (ok _ _ a)).2.2,
    fun _ _ _ a b => (rise _ _ _ a b (ok _ _ a)).2⟩

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t n m r l c u B H W Y Z : V}
local notation "X" => z.ops.El (z.model.space I D)

theorem fusion_chain (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (x : X) (f : A.Fusion K F G x.val u B) : ∃ w, A.Chain K F u B x.val w := by
  apply A.chain_make x f
  rintro n c ⟨m,r,e,s,win⟩
  obtain ⟨_,hn,hm,hr,low⟩ := f.ser.2.1 _ _ _ _ e
  obtain ⟨j,l,t,a,b,ss,ww⟩ := z.fusion_step d A x f hn hm hr low
    ((A.high_code _ _ _ _ _ x).mp win) s
  exact ⟨j,(f.ser.2.1 _ _ _ _ a).1,⟨l,t,a,ss,(A.high_code _ _ _ _ _ x).mpr ww⟩,
    n,m,r,l,t,e,a,b⟩

end ZFAD
end
end IU872.ZF

