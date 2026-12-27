import MarkHistory
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {O : V}

theorem mark_open_cut (opn : h.CapOpen O) (hk : M.E k M.N) :
    ∃ n Q, M.E n M.N ∧ h.PrefixCap k h.tape Q ∧
      ∀ x, M.E x O → ¬ M.E x Q → h.Whole O n x := by
  obtain ⟨n,Q,hn,c,w⟩ := h.coin_approx_prefix opn.1 opn.2 hk
  refine ⟨n,Q,hn,c,?_⟩
  intro x xo xq y hy eq
  obtain ⟨a,fa,ax⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp (opn.1 _ xo))
  apply w _ xo xq _ hy _ fa ax
  intro u hu
  obtain ⟨i,v,hi,_,rfl⟩ := fa.1 _ hu
  exact (eq i hi v).mp (ax _ hu)

/-- Membership outside an exceptional set is decided by an actual
bounded initial segment. -/
def MarkWindow (A O n : V) :=
  ∀ x y, M.E x h.tape → M.E y h.tape → ¬ M.E x O → ¬ M.E y O →
    M.Same n x y → M.E x A → M.E y A

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
open Ops.Model
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y t r u v w s p e : V}

/-- A hull for the opposite decision at each precision. Only the
errors of the finite tests are pooled. No sequence of hull choices
or common selection of representatives is presupposed. -/
theorem mark_hulls (sa : z.ops.Sub A z.model.tape) (hk : E k z.ops.N) :
    ∃ Q, z.model.PrefixCap k z.model.tape Q ∧
      ∀ l, E l z.ops.N → ∃ O n, E n z.ops.N ∧ z.ops.Sub A O ∧
        (∀ x, E x O → ¬ E x Q → z.model.Whole O n x) ∧
        ∀ K, z.model.ClosedIn K → z.ops.Sub K O → (∀ t, E t K → ¬ E t A) → z.model.Fits l K := by
  let M := z.ops
  let h := z.model
  obtain ⟨T,et⟩ := h.cap_table
  obtain ⟨D,_,ed⟩ := h.graph M.N (M.pow h.tape) (fun l O => h.Hull T A l O)
    (by unfold Hull ClosedIn CapOpen Thin Ops.Same Ops.IsFun Ops.Sub; zf_form)
  let p := fun l Q => ∃ O n, M.App D l O ∧ M.E n M.N ∧
    ∀ x, M.E x O → ¬ M.E x Q → h.Whole O n x
  obtain ⟨Q,cq,pool⟩ := z.prefix_spill hk p (by unfold p Whole Ops.Same; zf_form) (by
    intro l j hl add
    obtain ⟨v,hv,_,un⟩ := h.add_total hk hl
    obtain rfl := un _ add
    obtain ⟨O,a⟩ := h.hull_exists et sa hl
    obtain ⟨n,Q,hn,cq,w⟩ := h.mark_open_cut a.1 (h.ind.2 _ hv)
    exact ⟨Q,cq,O,n,(ed _ _).mpr ⟨hl,h.pow.mpr a.1.1,a⟩,hn,w⟩)
  refine ⟨Q,cq,?_⟩
  intro l hl
  obtain ⟨P,sub,O,n,lo,hn,w⟩ := pool _ hl
  have t := ((ed _ _).mp lo).2.2
  exact ⟨O,n,hn,t.2.1,fun _ e no => w _ e (fun a => no (sub _ a)),
    fun _ a b c => (h.thin_iff et hl).mp (t.2.2 _ a b c)⟩

/-- A decision on the tape carrier can be sampled on one finite
window at each requested native prefix error. -/
theorem mark_window (A : V) (hk : E k z.ops.N) :
    ∃ O n, E n z.ops.N ∧ z.model.PrefixCap k z.model.tape O ∧ z.model.MarkWindow A O n := by
  let M := z.ops
  let h := z.model
  have hs := h.ind.2 _ hk
  have ht := h.ind.2 _ hs
  obtain ⟨B,be⟩ := h.sep h.tape (fun x => ¬ M.E x A) (by zf_form)
  obtain ⟨Q,cq,hulls⟩ := z.mark_hulls (A:=B) (fun _ a => ((be _).mp a).1) ht
  let good := fun x => ∃ n, M.E n M.N ∧
    ∀ y, M.E y h.tape → ¬ M.E y Q → M.Same n x y → M.E y A
  obtain ⟨G,ge⟩ := h.sep h.tape good (by unfold good Ops.Same; zf_form)
  have opn : h.CapOpen G := by
    apply h.cap_near (fun _ a => ((ge _).mp a).1)
    intro x hx
    obtain ⟨_,n,hn,w⟩ := (ge _).mp hx
    exact ⟨_,hn,fun y hy eq => (ge _).mpr ⟨hy,n,hn,
      fun t a b c => w t a b (same_join eq c)⟩⟩
  obtain ⟨D,de⟩ := h.sep h.tape (fun x => M.E x A ∧ ¬ M.E x Q ∧ ¬ M.E x G) (by zf_form)
  have small : ¬ h.TapeLarge D := by
    intro large
    obtain ⟨I,_,id⟩ := h.graph h.tape h.tape (fun x y => x = y) (by zf_form)
    obtain ⟨K,F,read⟩ := z.solovay_local (G:=I) large
      (fun x hx _ => ⟨x,hx,(id _ _).mpr ⟨hx,hx,rfl⟩⟩)
    have inD (x) (hx : E x K) : E x D := by
      obtain ⟨u,_,v,_⟩ := read.function.2 _ hx
      exact (read.correct _ _ v).1
    obtain ⟨l,hl,big⟩ := read.large
    obtain ⟨O,n,hn,bo,w,thin⟩ := hulls l hl
    have ko : M.Sub K O := by
      intro x hx
      obtain ⟨tx,_,_,ng⟩ := (de _).mp (inD _ hx)
      apply Classical.byContradiction
      intro no
      apply ng
      refine (ge _).mpr ⟨tx,n,hn,?_⟩
      intro y hy yq eq
      exact Classical.byContradiction (fun ny =>
        no (w _ (bo _ ((be _).mpr ⟨hy,ny⟩)) yq x tx (same_flip eq)))
    obtain ⟨P,cp,kp⟩ := thin K read.closed ko
      (fun x hx xb => ((be _).mp xb).2 ((de _).mp (inD _ hx)).2.1)
    obtain ⟨x,_,hx,no⟩ := big _ cp
    exact no (kp _ hx)
  have cover : ∃ P, h.PrefixCap (M.succ (M.succ k)) h.tape P ∧ M.Sub D P := by
    apply Classical.byContradiction
    intro no
    apply small
    refine ⟨_,ht,fun P cp => ?_⟩
    apply Classical.byContradiction
    intro bad
    exact no ⟨P,cp,fun x hx => Classical.byContradiction (fun xp =>
      bad ⟨x,((de x).mp hx).1,hx,xp⟩)⟩
  obtain ⟨P,cp,dp⟩ := cover
  obtain ⟨R,cr,qr,pr⟩ := h.cap_pair hs cq cp
  obtain ⟨n,U,hn,cu,cut⟩ := h.mark_open_cut opn hs
  obtain ⟨O,co,ro,uo⟩ := h.cap_pair hk cr cu
  refine ⟨O,n,hn,co,?_⟩
  intro x y hx hy xo yo eq xa
  have xg : E x G := Classical.byContradiction fun ng =>
    xo (ro _ (pr _ (dp _ ((de _).mpr ⟨hx,xa,fun a => xo (ro _ (qr _ a)),ng⟩))))
  have yg := cut _ xg (fun a => xo (uo _ a)) _ hy eq
  obtain ⟨_,_,_,w⟩ := (ge _).mp yg
  exact w _ hy (fun a => yo (ro _ (qr _ a))) (fun _ _ _ => Iff.rfl)

end
end IU872.ZF.ZFAD
