import ReadClass

namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 6000000
noncomputable section
namespace Ops.Model.ArrayData
variable {M : Ops V} {h : M.Model} {D q I a L G K F r x v t : V}
variable (A : h.ArrayData D q I a)
local notation "X" => M.El (h.space I D)

def Hits (K x : V) := ∃ r, M.E r K ∧ A.CoinDraw r x

theorem hits_prob (d : h.Degrees D q L) (ck : h.ClosedIn K) (big : h.TapeLarge K) :
    A.Prob (fun x => A.Hits K x.val) := by
  obtain ⟨H,rep⟩ := h.intro_test (h.space I D) (A.Hits K)
    (by unfold Hits CoinDraw Read Enc; zf_form)
    (q:=fun x => A.Hits K x.val) (fun _ => Iff.rfl)
  apply (A.exact_mass ⟨H,rep⟩).mpr
  apply (h.mass_rep rep).mpr
  apply (A.coin_mass_iff d rep.1).mpr
  obtain ⟨O,eo⟩ := h.sep h.tape (fun r => ¬ M.E r K) (by zf_form)
  have opn : h.CapOpen O := by
    apply h.cap_near (fun _ e => ((eo _).mp e).1)
    intro r ro
    obtain ⟨hr,nk⟩ := (eo _).mp ro
    obtain ⟨n,hn,w⟩ := ck.2 r hr nk
    exact ⟨n,hn,fun _ hu s => (eo _).mpr ⟨hu,w _ hu s⟩⟩
  obtain ⟨k,hk,lb⟩ := big
  refine ⟨O,⟨opn.1,opn.2,k,hk,?_⟩,?_⟩
  · intro P cp
    obtain ⟨r,hr,rk,rp⟩ := lb _ cp
    exact ⟨r,hr,fun e => ((eo _).mp e).2 rk,rp⟩
  · intro r x hr no rx
    have hx : M.E x (h.space I D) := by
      obtain ⟨_,_,_,e⟩ := id rx
      exact (h.app_mem A.draws e).2
    exact (rep.2 ⟨x,hx⟩).mpr ⟨r,Classical.byContradiction (fun f => no ((eo _).mpr ⟨hr,f⟩)),rx⟩

structure Readback (G K F : V) : Prop where
  fg : M.IsFun G (h.space I D) D
  closed : h.ClosedIn K
  large : h.TapeLarge K
  full : A.Prob (fun x => A.Hits K x.val)
  ff : M.IsFun F K h.tape
  continuous : ∀ x t n, M.App F x t → M.E n M.N → ∃ m, M.E m M.N ∧
    ∀ u v, M.App F u v → M.Same m x u → M.Same n t v
  lists : ∀ r t x v, M.App F r t → A.CoinDraw r x → M.App G x v → h.ReadsClass v t

theorem readback_relation (d : h.Degrees D q L) (fg : M.IsFun G (h.space I D) D) :
    ∃ B, (∀ r, M.E r h.tape → ∃ t, M.E t h.tape ∧ M.App B r t) ∧
      ∀ r t x v, M.App B r t → A.CoinDraw r x → M.App G x v → h.ReadsClass v t := by
  obtain ⟨B,_,eb⟩ := h.graph h.tape h.tape (fun r t => ∃ x v,
    A.CoinDraw r x ∧ M.App G x v ∧ h.ReadsClass v t)
    (by unfold CoinDraw ReadsClass Read Enc IsFun; zf_form)
  refine ⟨B,?_,?_⟩
  · intro r hr
    obtain ⟨x,hx,rx,_⟩ := A.coin_draw r hr
    obtain ⟨v,hv,xv,_⟩ := fg.2 _ hx
    obtain ⟨t,ht,e⟩ := h.lists_exist d hv
    exact ⟨t,ht,(eb _ _).mpr ⟨hr,ht,x,v,rx,xv,e⟩⟩
  intro r t x v rt rx xv
  obtain ⟨hr,_,y,w,ry,yw,e⟩ := (eb _ _).mp rt
  obtain ⟨_,_,_,un⟩ := A.coin_draw r hr
  obtain rfl := (un y ry).trans (un x rx).symm
  exact h.app_unique fg yw xv ▸ e

end Ops.Model.ArrayData
namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {D q I a L G K F J b i x v t : V}
local notation "X" => z.ops.El (z.model.space I D)

theorem local_readback (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (fg : z.ops.IsFun G (z.model.space I D) D)
    {p : X → Prop} (cp : z.ops.Internal _ p) (full : A.Prob p) :
    ∃ K F, A.Readback G K F ∧ ∀ r, E r K → ∀ x : X, A.CoinDraw r x.val → p x := by
  let h := z.model
  obtain ⟨H,rep⟩ := cp
  have large := (h.mass_rep rep).mp ((A.exact_mass ⟨H,rep⟩).mp full)
  obtain ⟨O,⟨_,_,k,hk,pay⟩,ok⟩ := (A.coin_mass_iff d rep.1).mp large
  obtain ⟨C,ec⟩ := h.sep h.tape (fun r => ¬ z.ops.E r O) (by zf_form)
  have big : h.TapeLarge C := by
    refine ⟨k,hk,?_⟩
    intro P cap
    obtain ⟨r,hr,rp,out⟩ := pay _ cap
    exact ⟨r,hr,(ec _).mpr ⟨hr,rp⟩,out⟩
  obtain ⟨B,tot,corr⟩ := A.readback_relation d fg
  obtain ⟨K,F,s⟩ := z.solovay_local (G:=B) big (fun _ e _ => tot _ e)
  refine ⟨K,F,⟨fg,s.closed,s.large,A.hits_prob d s.closed s.large,s.function,
    s.continuous,fun _ _ _ _ e => corr _ _ _ _ (s.correct _ _ e).2⟩,?_⟩
  intro r rk x rx
  obtain ⟨t,_,rt,_⟩ := s.function.2 _ rk
  obtain ⟨hr,no⟩ := (ec _).mp (s.correct _ _ rt).1
  exact (rep.2 x).mp (ok r _ hr no rx)

end ZFAD
end
end IU872.ZF

