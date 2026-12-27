import UsePrograms
import CoinProject

/-! Transfer the price of a prefix cover to an arbitrary row. This allows
one program witnessing a failure of the lower bound to be retained, with
positive outer measure in the single tape space. -/
namespace IU872.ZF
universe u
variable {V : Type u}

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3500000

def UseFailure := ∃ v c F k, M.E v h.tape ∧ M.E c h.tape ∧ h.UProgram F ∧
  M.E k M.N ∧ ¬ h.TuringLe c v ∧ ∀ O, h.PrefixCap k h.tape O →
    ∃ x y, M.E x h.tape ∧ M.E y h.tape ∧ M.Flattens v x y ∧ M.App F y c ∧ ¬ M.E x O

theorem use_row_cap {J i k O : V} (sj : M.Sub J M.N) (hi : M.E i J)
    (cap : h.PrefixCap k h.tape O) :
    ∃ P, M.CostCover J (h.space J h.tape) k P ∧
      ∀ z, M.E z (h.space J h.tape) → ∀ t, M.App z i t → M.E t O → M.E z P := by
  let I := M.succ M.zero
  have hI : M.E I M.N := h.ind.2 _ h.ind.1
  have si : M.Sub I M.N := (h.nat_props hI).1
  have singleton {a} (ha : M.E a I) : a = M.zero :=
    (h.succ.mp ha).resolve_left (fun e => h.empty e)
  obtain ⟨P,ep⟩ := h.sep (h.space I h.tape)
    (fun z => ∀ t, M.App z M.zero t → M.E t O) (by zf_form)
  have opn : M.SquareOpen I (h.space I h.tape) P := by
    refine ⟨fun _ e => ((ep _).mp e).1,?_⟩
    intro x hx
    obtain ⟨fx,all⟩ := (ep _).mp hx
    obtain ⟨t,_,xt,_⟩ := (h.space_iff.mp fx).2 M.zero h.ord_next
    obtain ⟨n,c,hn,fc,ct,inside⟩ := cap.2.1 t (all _ xt)
    obtain ⟨m,hm,sm,bm⟩ := h.take_max hn hI
    obtain ⟨K,f,ck,ff,fx',near⟩ := h.take_window si fx hm
    refine ⟨m,K,f,hm,ck,ff,fx',?_⟩
    intro y hy fy
    refine (ep _).mpr ⟨hy,?_⟩
    intro u yu
    apply inside u (h.app_mem (h.space_iff.mp hy) yu).2
    intro a ha
    obtain ⟨j,v,hj,_,rfl⟩ := fc.1 _ ha
    exact (near y hy fy _ j h.ord_next (bm _ h.ord_next) (sm _ hj) t u xt yu v).mp (ct _ ha)
  have co : M.CostCover I (h.space I h.tape) k P := by
    refine ⟨opn,h.cheap_iff.mpr ?_⟩
    intro n hn K ck B hb
    obtain ⟨F,ef⟩ := h.sep (h.space n M.two)
      (fun c => ∀ t, M.E t h.tape → M.Sub c t → M.E t O) (by unfold Sub; zf_form)
    have price := cap.2.2 n hn F fun c => (ef _).trans (and_congr h.space_iff Iff.rfl)
    refine h.dprice_iff.mp (h.match_price (h.df_cells hn ck) (h.df_nat hn)
      (fun a j => a = M.op M.zero j) (by zf_form)
      (fun _ _ _ l r => (h.op_inj.mp (l.symm.trans r)).2)
      (fun _ _ _ l r => l.trans r.symm) (fun _ e => ((hb _).mp e).1) ?_ price)
    intro a c ha fc agree
    refine (ef _).mpr ⟨h.space_iff.mpr fc,?_⟩
    intro t ht ct
    obtain ⟨z,fz,zt⟩ := h.const_fun I ht
    have az : M.Matches a z := by
      intro i j v av
      have cell := (h.app_mem (h.space_iff.mp ((hb _).mp ha).1) av).1
      obtain ⟨i',j',hi',_,hj,e⟩ := (ck _).mp cell
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
      obtain rfl := singleton hi'
      exact ⟨t,zt _ hi',ct _ ((agree _ _ cell hj rfl v).mp av)⟩
    have zp := ((hb _).mp ha).2 z (h.space_iff.mpr fz) az
    exact ((ep _).mp zp).2 t (zt _ h.ord_next)
  obtain ⟨e,fe,ee⟩ := h.const_fun I hi
  have inj : M.Injects e I J := ⟨fe,fun _ _ _ a b =>
    (singleton (h.app_mem fe a).1).trans (singleton (h.app_mem fe b).1).symm⟩
  obtain ⟨Q,cq,eq⟩ := h.cost_take_open si sj inj co
  refine ⟨Q,cq,?_⟩
  intro z hz t zt hit
  obtain ⟨x,fx,take⟩ := h.take_exists inj (h.space_iff.mp hz)
  refine (eq _).mpr ⟨hz,x,(ep _).mpr ⟨h.space_iff.mpr fx,?_⟩,take⟩
  intro u xu
  obtain rfl := h.app_unique (h.space_iff.mp hz) zt ((take _ _ (ee _ h.ord_next) u).mp xu)
  exact hit

end Ops.Model

namespace ZFAD
variable {R : V → V → Prop} (z : ZFAD R) {J D q L b : V}
set_option maxHeartbeats 3500000

/-- A failure of almost-sure lower-cone avoidance gives one uniform
program and one positive precision at which every prefix cover misses
some successful oracle. No degree parameters or arrays remain. -/
theorem use_failure (d : z.model.Degrees D q L) (B : z.model.ArrayData D q J b)
    (bad : B.ExceptionalLower L) : z.model.UseFailure := by
  obtain ⟨i,v,β,a,hi,iv,qv,ha,outside,no⟩ := bad
  obtain ⟨c,hc,qc⟩ := d.cover.2 _ ha
  have hv := (z.model.app_mem B.param iv).2
  have nc : ¬ z.model.TuringLe c v := fun cv => outside ((d.order _ _ _ _ qc qv).mpr cv)
  obtain ⟨r,typed,det,complete⟩ := z.model.use_program_codes
  obtain ⟨G,_,eg⟩ := z.model.graph z.model.tape z.model.tape
    (fun x y => z.ops.Flattens v x y) (Ops.FO.flattens .c (.prev .root) .last)
  let X := z.model.space J z.model.tape
  let P := fun (w : z.ops.El X) (n : z.ops.El z.ops.N) =>
    ∀ F x y, z.ops.App r n.val F → z.ops.App w.val i x → z.ops.App G x y → ¬ z.ops.App F y c
  have fam : z.ops.Family X z.ops.N P :=
    z.model.family_of_formula X z.ops.N
      (fun w n => ∀ F x y, z.ops.App r n F → z.ops.App w i x → z.ops.App G x y →
        ¬ z.ops.App F y c) (by zf_form) (fun _ _ => Iff.rfl)
  apply Classical.byContradiction
  intro none
  have each (n : z.ops.El z.ops.N) : z.ops.AE J X (fun w => P w n) := by
    intro k hk
    by_cases active : ∃ F, z.ops.App r n.val F
    · obtain ⟨F,nf⟩ := active
      have ex : ∃ O, z.model.PrefixCap k z.model.tape O ∧
          ∀ x y, z.ops.App G x y → z.ops.App F y c → R x O := by
        apply Classical.byContradiction
        intro fail
        refine none ⟨v,c,F,k,hv,hc,(typed _ _ nf).2,hk,nc,?_⟩
        intro O cap
        apply Classical.byContradiction
        intro missed
        refine fail ⟨O,cap,?_⟩
        intro x y xy yc
        obtain ⟨hx,hy,flat⟩ := (eg _ _).mp xy
        exact Classical.byContradiction fun notin => missed ⟨x,y,hx,hy,flat,yc,notin⟩
      obtain ⟨O,cap,inO⟩ := ex
      obtain ⟨Q,cq,hit⟩ := z.model.use_row_cap B.subset hi cap
      refine ⟨Q,cq,?_⟩
      intro w
      by_cases out : R w.val Q
      · exact .inr out
      left
      intro H x y nh wx xy yc
      obtain rfl := det _ _ _ nf nh
      exact out (hit _ w.property _ wx (inO _ _ xy yc))
    · exact ⟨_,z.model.empty_cover J k,fun _ =>
        .inl (fun F _ _ nf => (active ⟨F,nf⟩).elim)⟩
  apply no
  intro k hk
  obtain ⟨Q,cq,hit⟩ := z.dyadic_ae_family B.subset fam each k hk
  refine ⟨Q,cq,fun w => (hit w).imp_left ?_⟩
  intro all a' ia' low
  obtain ⟨_,_,draw⟩ := (B.draw_iff _ _).mp (B.draws.rep.2 w)
  obtain ⟨x,hx,wx,_⟩ := (z.model.space_iff.mp w.property).2 _ hi
  obtain ⟨y,flat,qy⟩ := draw _ hi _ _ _ iv wx ia'
  have hy := (z.model.app_mem d.cover.1 qy).1
  obtain ⟨n,F,nf,yc⟩ := complete y hy c (z.model.partial_tape hc) ((d.order _ _ _ _ qc qy).mp low)
  exact all ⟨n,(typed _ _ nf).1⟩ F x y nf wx ((eg _ _).mpr ⟨hx,hy,flat⟩) yc

end ZFAD
end IU872.ZF
