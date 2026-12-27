import ReadGame

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {K L : V}

def ClosedIn (K : V) := M.Sub K h.tape ∧ ∀ x, M.E x h.tape → ¬ M.E x K →
  ∃ n, M.E n M.N ∧ ∀ y, M.E y h.tape → M.Same n x y → ¬ M.E y K

theorem cap_near (so : M.Sub O h.tape)
    (e : ∀ x, M.E x O → ∃ n, M.E n M.N ∧ h.Whole O n x) : h.CapOpen O := by
  refine ⟨so,?_⟩
  intro x hx
  obtain ⟨n,hn,w⟩ := e _ hx
  obtain ⟨c,fc,cx⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp (so _ hx))
  exact ⟨n,c,hn,fc,cx,fun y hy cy => w y hy (h.use_prefix_same (so _ hx) hy fc cx cy)⟩

theorem compact_in (ck : h.ClosedIn K) (opn : h.CapOpen O) (sub : M.Sub K O) :
    ∃ n, M.E n M.N ∧ ∀ x, M.E x K → h.Whole O n x := by
  obtain ⟨D,_,ed⟩ := h.graph M.N h.tape (fun n x => M.E x K ∧ ¬ h.Whole O n x)
    (by unfold Whole Same; zf_form)
  apply Classical.byContradiction
  intro no
  have level (n) (hn : M.E n M.N) : ∃ t, M.App D n t := by
    apply Classical.byContradiction
    intro miss
    apply no
    exact ⟨n,hn,fun _ e => Classical.byContradiction fun f =>
      miss ⟨_,(ed _ _).mpr ⟨hn,ck.1 _ e,e,f⟩⟩⟩
  obtain ⟨t,ht,late⟩ := h.dyadic_compact_tape D (fun _ _ e => ((ed _ _).mp e).2.1) level
  have tk : M.E t K := by
    apply Classical.byContradiction
    intro nt
    obtain ⟨n,hn,none⟩ := ck.2 t ht nt
    obtain ⟨m,s,_,_,ds,same⟩ := late _ hn _ hn
    obtain ⟨_,hs,sk,_⟩ := (ed _ _).mp ds
    exact none _ hs same sk
  obtain ⟨n,hn,ev⟩ := h.whole_eventual opn (sub _ tk)
  obtain ⟨m,s,_,le,ds,same⟩ := late _ hn _ hn
  exact ((ed _ _).mp ds).2.2.2 fun y hy sy =>
    ev _ (fun _ e => e) y hy (same_join same (same_cut sy le))

def Fits (k K : V) := ∃ O, h.PrefixCap k h.tape O ∧ M.Sub K O

theorem bank_fits (hn : M.E n M.N) (sk : M.Sub K h.tape)
    (eb : ∀ a, M.E a B ↔ M.IsFun a n M.two ∧ ∃ t, M.E t K ∧ M.Sub a t)
    (p : M.DPrice k B (h.space n M.two)) : h.Fits k K := by
  obtain ⟨P,cp,hit⟩ := h.coin_prefix_price hn
    (fun _ e => h.space_iff.mpr ((eb _).mp e).1) p
  refine ⟨P,cp,?_⟩
  intro x hx
  obtain ⟨a,fa,ax⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp (sk _ hx))
  exact hit x (sk _ hx) a ((eb _).mpr ⟨fa,x,hx,ax⟩) ax

theorem closed_halve (ck : h.ClosedIn K) (cl : h.ClosedIn L)
    (dis : ∀ x, M.E x K → ¬ M.E x L)
    (co : h.PrefixCap k h.tape O) (sk : M.Sub K O) (sl : M.Sub L O)
    (big : ¬ h.Fits (M.succ k) K) : h.Fits (M.succ k) L := by
  obtain ⟨P,ep⟩ := h.sep h.tape (fun x => ¬ M.E x L) (by zf_form)
  have opn : h.CapOpen P := by
    apply h.cap_near (fun _ e => ((ep _).mp e).1)
    intro x xp
    obtain ⟨hx,xl⟩ := (ep _).mp xp
    obtain ⟨n,hn,w⟩ := cl.2 x hx xl
    exact ⟨n,hn,fun y hy xy => (ep _).mpr ⟨hy,w _ hy xy⟩⟩
  obtain ⟨i,hi,wi⟩ := h.compact_in ck opn (fun x e => (ep _).mpr ⟨ck.1 _ e,dis x e⟩)
  obtain ⟨j,hj,wj⟩ := h.compact_in ck (h.cap_open co) sk
  obtain ⟨l,hl,wl⟩ := h.compact_in cl (h.cap_open co) sl
  obtain ⟨m,hm,im,jm⟩ := h.take_max hi hj
  obtain ⟨n,hn,mn,ln⟩ := h.take_max hm hl
  obtain ⟨A,ea⟩ := h.sep (h.space n M.two) (fun a => ∃ t, M.E t K ∧ M.Sub a t)
    (by unfold Sub; zf_form)
  obtain ⟨B,eb⟩ := h.sep (h.space n M.two) (fun a => ∃ t, M.E t L ∧ M.Sub a t)
    (by unfold Sub; zf_form)
  obtain ⟨F,ef⟩ := h.sep (h.space n M.two)
    (fun a => ∀ t, M.E t h.tape → M.Sub a t → M.E t O) (by unfold Sub; zf_form)
  have cap := co.2.2 n hn F (fun a => (ef a).trans (and_congr h.space_iff Iff.rfl))
  apply h.bank_fits hn cl.1 (fun a => (eb a).trans (and_congr h.space_iff Iff.rfl))
  refine h.coin_price_rest (A:=A) (h.df_space (h.df_nat hn)) ?_ ?_ ?_ cap
    (fun p => big (h.bank_fits hn ck.1
      (fun a => (ea a).trans (and_congr h.space_iff Iff.rfl)) p))
  · intro a e
    obtain ⟨ha,x,hx,ax⟩ := (ea _).mp e
    exact (ef _).mpr ⟨ha,fun y hy ay => wj _ hx y hy (same_cut
      (h.use_prefix_same (ck.1 _ hx) hy (h.space_iff.mp ha) ax ay) (fun _ v => mn _ (jm _ v)))⟩
  · intro a e
    obtain ⟨ha,x,hx,ax⟩ := (eb _).mp e
    exact (ef _).mpr ⟨ha,fun y hy ay => wl _ hx y hy (same_cut
      (h.use_prefix_same (cl.1 _ hx) hy (h.space_iff.mp ha) ax ay) ln)⟩
  · intro a e f
    obtain ⟨ha,x,hx,ax⟩ := (ea _).mp e
    obtain ⟨_,y,hy,ay⟩ := (eb _).mp f
    exact ((ep _).mp (wi _ hx y (cl.1 _ hy) (same_cut
      (h.use_prefix_same (ck.1 _ hx) (cl.1 _ hy) (h.space_iff.mp ha) ax ay)
      (fun _ v => mn _ (im _ v))))).2 hy

end
end IU872.ZF.Ops.Model

