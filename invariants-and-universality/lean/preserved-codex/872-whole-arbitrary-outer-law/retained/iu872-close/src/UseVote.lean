import UseClosed
import CoinCylinder
import CoinBudget

/-! Compactness gives a common finite level for computing a specified
bit throughout a closed set. A vote is semantic until one has proved
effective enumeration of the corresponding computation certificates. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {O v c F i b n d m H B : V}

/-- The indicated bit is forced on the whole cylinder. -/
def CylinderValue (F v i b a : V) :=
  ∀ x, M.E x h.tape → M.Sub a x →
    ∃ y f, M.E y h.tape ∧ M.Flattens v x y ∧ M.App F y f ∧ M.App f i b

def Vote (F v n d i b : V) :=
  ∃ m H B, M.E m M.N ∧ M.Sub n m ∧
    (∀ a, M.E a H ↔ M.IsFun a m M.two ∧ M.Sub d a) ∧ M.Sub B H ∧
    ¬ M.DPrice (M.succ M.zero) B H ∧ ∀ a, M.E a B → h.CylinderValue F v i b a

theorem vote_level (hv : M.E v h.tape) (u : h.UFamily F)
    (pos : h.CoinPositive O)
    (hit : ∀ x, M.E x h.tape → ¬ M.E x O →
      ∃ y, M.E y h.tape ∧ M.Flattens v x y ∧ M.App F y c)
    (ib : M.App c i b) :
    ∃ m, M.E m M.N ∧ ∀ x, M.E x h.tape → ¬ M.E x O →
      ∀ a, M.IsFun a m M.two → M.Sub a x → h.CylinderValue F v i b a := by
  apply Classical.byContradiction
  intro no
  obtain ⟨G,_,eg⟩ := h.graph h.tape h.tape (fun x y => M.Flattens v x y)
    (FO.flattens .c (.prev .root) .last)
  let p := fun m x => ¬ M.E x O ∧ ∃ a, M.IsFun a m M.two ∧ M.Sub a x ∧
    ¬ ∀ r, M.E r h.tape → M.Sub a r → ∃ y f, M.App G r y ∧ M.App F y f ∧ M.App f i b
  obtain ⟨D,_,ed⟩ := h.graph M.N h.tape p (by unfold p IsFun Sub; zf_form)
  have often (m) (hm : M.E m M.N) : ∃ x, M.App D m x := by
    apply Classical.byContradiction
    intro fail
    apply no
    refine ⟨m,hm,?_⟩
    intro x hx xo a fa ax
    apply Classical.byContradiction
    intro bad
    refine fail ⟨x,(ed _ _).mpr ⟨hm,hx,xo,a,fa,ax,?_⟩⟩
    intro ok
    apply bad
    intro r hr ar
    obtain ⟨y,f,ry,yf,fb⟩ := ok _ hr ar
    obtain ⟨_,hy,j⟩ := (eg _ _).mp ry
    exact ⟨y,f,hy,j,yf,fb⟩
  obtain ⟨x,hx,late⟩ := h.dyadic_compact_tape D (fun _ _ a => ((ed _ _).mp a).2.1) often
  have out : ¬ M.E x O := by
    intro xo
    obtain ⟨l,s,hl,fs,sx,unit⟩ := pos.2.1 _ xo
    obtain ⟨m,r,_,_,dr,same⟩ := late _ hl _ hl
    obtain ⟨_,hr,ro,_⟩ := (ed _ _).mp dr
    apply ro
    apply unit _ hr
    intro e he
    obtain ⟨j,w,hj,_,rfl⟩ := fs.1 _ he
    exact (same j hj w).mp (sx _ he)
  obtain ⟨y,_,flat,yc⟩ := hit _ hx out
  obtain ⟨l,s,hl,fs,sx,ok⟩ := h.use_value_open hv u hx flat yc ib
  obtain ⟨m,r,_,lm,dr,same⟩ := late _ hl _ hl
  obtain ⟨_,hr,_,a,fa,ar,bad⟩ := (ed _ _).mp dr
  apply bad
  intro z hz az
  have sz : M.Sub s z := by
    intro e he
    obtain ⟨j,w,hj,_,rfl⟩ := fs.1 _ he
    obtain ⟨t,_,at',_⟩ := fa.2 _ (lm _ hj)
    have rw' := (same _ hj w).mp (sx _ he)
    obtain rfl := h.app_unique (h.space_iff.mp hr) rw' (ar _ at' : M.App r j t)
    exact az _ at'
  obtain ⟨y',f,hy,j,yf,fb⟩ := ok _ hz sz
  exact ⟨y',f,(eg _ _).mpr ⟨hz,hy,j⟩,yf,fb⟩

include h in
private theorem vote_zero (H : V) : M.DPrice M.zero H H := by
  let X := h.prod (h.space M.zero M.two) H
  have t (x) (hx : M.E x X) : ∃ y, M.E y H ∧ (∃ z, x = M.op z y) ∧
      ∀ v, M.E v H → (∃ z, x = M.op z v) → v = y := by
    obtain ⟨z,y,_,hy,rfl⟩ := h.prod_iff.mp hx
    exact ⟨y,hy,⟨_,rfl⟩,fun _ _ ⟨_,e⟩ => (h.op_inj.mp e).2.symm⟩
  obtain ⟨f,ff,ef⟩ := h.function X H (fun x y => ∃ z, x = M.op z y) (by zf_form) t
  refine h.dprice_iff.mpr ⟨f,ff,?_⟩
  intro x y v a b
  obtain ⟨hx,_,p,rfl⟩ := (ef _ _).mp a
  obtain ⟨hy,_,q,rfl⟩ := (ef _ _).mp b
  exact h.op_inj.mpr ⟨h.fun_ext (h.space_iff.mp (h.op_mem.mp hx).1)
    (h.space_iff.mp (h.op_mem.mp hy).1) (fun _ e => (h.empty e).elim),rfl⟩

/-- Two internal majorities in the same bank have a common word. -/
theorem vote_meet {C : V} (dh : h.DFin H)
    (sb : M.Sub B H) (sc : M.Sub C H)
    (bb : ¬ M.DPrice (M.succ M.zero) B H)
    (bc : ¬ M.DPrice (M.succ M.zero) C H) :
    ∃ a, M.E a B ∧ M.E a C := by
  apply Classical.byContradiction
  intro no
  exact bc (h.coin_price_rest dh sb sc (fun a e t => no ⟨a,e,t⟩) (h.vote_zero H) bb)

/-- One cylinder for the entire graph. At each internal index, the
actual output is exactly the bit forced on a strict majority of the
finer words at some internal level. -/
theorem vote_iff (hv : M.E v h.tape) (u : h.UFamily F)
    (pos : h.CoinPositive O)
    (hit : ∀ x, M.E x h.tape → ¬ M.E x O →
      ∃ y, M.E y h.tape ∧ M.Flattens v x y ∧ M.App F y c) :
    ∃ n d, M.E n M.N ∧ M.IsFun d n M.two ∧
      ∀ i b, M.App c i b ↔ h.Vote F v n d i b := by
  obtain ⟨n,d,hn,fd,large⟩ := h.coin_cylinder pos
  refine ⟨n,d,hn,fd,?_⟩
  intro i b
  constructor
  · intro ib
    obtain ⟨l,hl,ok⟩ := h.vote_level hv u pos hit ib
    obtain ⟨m,hm,nm,lm⟩ := h.take_max hn hl
    obtain ⟨H,eh⟩ := h.sep (h.space m M.two) (fun a => M.Sub d a) (by unfold Sub; zf_form)
    have bank (a) : M.E a H ↔ M.IsFun a m M.two ∧ M.Sub d a :=
      (eh _).trans (and_congr h.space_iff Iff.rfl)
    obtain ⟨B,eb⟩ := h.sep H (fun a => ∃ t, M.E t h.tape ∧ M.Sub a t ∧ ¬ M.E t O)
      (by unfold Sub; zf_form)
    refine ⟨m,H,B,hm,nm,bank,fun _ e => ((eb _).mp e).1,large _ hm nm _ _ bank eb,?_⟩
    intro a ha x hx ax
    obtain ⟨ah,t,ht,at',to'⟩ := (eb _).mp ha
    obtain ⟨r,fr,ra⟩ := h.dyadic_restrict lm ((bank _).mp ah).1
    exact ok _ ht to' _ fr (fun _ e => at' _ (ra _ e)) _ hx (fun _ e => ax _ (ra _ e))
  · rintro ⟨m,H,B,hm,nm,bank,sb,bb,good⟩
    obtain ⟨C,ec⟩ := h.sep H (fun a => ∃ t, M.E t h.tape ∧ M.Sub a t ∧ ¬ M.E t O)
      (by unfold Sub; zf_form)
    have dh := h.df_sub (h.df_space (h.df_nat hm)) (show M.Sub H (h.space m M.two)
      from fun _ e => h.space_iff.mpr ((bank _).mp e).1)
    obtain ⟨a,ab,ac⟩ := h.vote_meet dh sb (fun _ e => ((ec _).mp e).1) bb
      (large _ hm nm _ _ bank ec)
    obtain ⟨_,t,ht,at',to'⟩ := (ec _).mp ac
    obtain ⟨y,hy,ty,yc⟩ := hit _ ht to'
    obtain ⟨r,f,hr,tr,rf,fb⟩ := good _ ab _ ht at'
    obtain rfl := h.flat_unique (h.tape_sub _ hy) (h.tape_sub _ hr) ty tr
    exact h.app_unique u.1 rf yc ▸ fb

/-- A counterexample here must fail the effective strict-majority
argument even though its output graph has this exact vote description. -/
def VoteFailure :=
  ∃ v c F n d, M.E v h.tape ∧ M.E c h.tape ∧ h.UProgram F ∧
    M.E n M.N ∧ M.IsFun d n M.two ∧ ¬ h.TuringLe c v ∧
    ∀ i b, M.App c i b ↔ h.Vote F v n d i b

theorem vote_failure (fail : h.UseClosedFailure) : h.VoteFailure := by
  obtain ⟨v,c,F,O,hv,hc,u,no,pos,hit⟩ := fail
  obtain ⟨n,d,hn,fd,eq⟩ := h.vote_iff hv u.1 pos hit
  exact ⟨v,c,F,n,d,hv,hc,u,hn,fd,no,eq⟩

end IU872.ZF.Ops.Model

