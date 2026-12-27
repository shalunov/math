import ReadSingle

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {I K L f g : V}

def Edited (K r : V) := ∃ n t, M.E n M.N ∧ M.E t K ∧
  ∀ j, M.E j M.N → ¬ M.E j n → ∀ b, M.App r j b ↔ M.App t j b

def TapeFull (P : V → Prop) := ∀ k, M.E k M.N → ∃ O, h.PrefixCap k h.tape O ∧
  ∀ t, M.E t h.tape → ¬ M.E t O → P t

theorem full_one (si : M.Sub I M.N) (sg : ∀ j, M.E j I ↔ j = i) (P : V → Prop) :
    h.TapeFull P ↔ M.AE I (h.space I h.tape) (fun x => ∀ r, M.App x.val i r → P r) := by
  have hi := (sg i).mpr rfl
  constructor
  · intro full k hk
    obtain ⟨U,cu,each⟩ := full _ hk
    obtain ⟨O,co,e⟩ := h.one_to_square si sg cu
    refine ⟨O,co,?_⟩
    intro x
    by_cases b : M.E x.val O
    · exact .inr b
    exact .inl fun _ a => each _ (h.app_mem (h.space_iff.mp x.property) a).2
      (fun u => b ((e _).mpr ⟨x.property,_,a,u⟩))
  · intro full k hk
    obtain ⟨O,co,each⟩ := full _ hk
    obtain ⟨U,cu,e⟩ := h.square_to_one si sg co
    refine ⟨U,cu,?_⟩
    intro r hr no
    obtain ⟨x,fx,all⟩ := h.const_fun I hr
    have notin : ¬ M.E x O := by
      intro xo
      obtain ⟨_,t,it,tu⟩ := (e _).mp xo
      exact no (h.app_unique fx it (all _ hi) ▸ tu)
    exact ((each ⟨x,h.space_iff.mpr fx⟩).resolve_right notin) r (all i hi)

include h in
theorem edit_append (hn : M.E n M.N)
    (e : ∀ i, M.E i M.N → ¬ M.E i n → ∀ b, M.App r i b ↔ M.App t i b)
    (ed : Edited (M:=M) K t) : Edited (M:=M) K r := by
  obtain ⟨m,v,hm,hv,d⟩ := ed
  obtain ⟨l,hl,nl,ml⟩ := h.take_max hn hm
  exact ⟨l,v,hl,hv,fun i hi no b => (e _ hi (fun a => no (nl _ a)) b).trans
    (d _ hi (fun a => no (ml _ a)) b)⟩

theorem edit_push (_si : M.Sub I M.N) (sg : ∀ j, M.E j I ↔ j = i)
    (hn : M.E n M.N) (ck : M.Cells I n C)
    (e : ∀ x, M.E x (h.space I h.tape) →
      (∀ w, M.E w (h.space I h.tape) → M.Off I C x w → M.E w O) → M.E x P)
    (hit : ∀ w, M.E w (h.space I h.tape) → ¬ M.E w O → ∀ t, M.App w i t → Edited (M:=M) K t) :
    ∀ x, M.E x (h.space I h.tape) → ¬ M.E x P → ∀ r, M.App x i r → Edited (M:=M) K r := by
  intro x hx xp r xr
  apply Classical.byContradiction
  intro no
  apply xp
  apply e _ hx
  intro w hw off
  apply Classical.byContradiction
  intro wo
  have hi := (sg i).mpr rfl
  obtain ⟨t,_,wt,_⟩ := (h.space_iff.mp hw).2 _ hi
  apply no
  apply h.edit_append hn _ (hit w hw wo t wt)
  intro j hj nj
  apply off _ _ hi hj _ _ _ xr wt
  intro ij
  obtain ⟨_,_,_,_,a,eq⟩ := (ck _).mp ij
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
  exact nj a

theorem edited_full (si : M.Sub I M.N) (sg : ∀ j, M.E j I ↔ j = i)
    (closed : h.ClosedIn K) (large : h.TapeLarge K) : h.TapeFull (Edited (M:=M) K) := by
  have hi := (sg i).mpr rfl
  obtain ⟨U,eu⟩ := h.sep h.tape (fun t => ¬ M.E t K) (by zf_form)
  have opn : h.CapOpen U := by
    refine h.cap_near (fun _ e => ((eu _).mp e).1) ?_
    intro x e
    obtain ⟨hx,no⟩ := (eu _).mp e
    obtain ⟨n,hn,miss⟩ := closed.2 _ hx no
    exact ⟨n,hn,fun _ hy s => (eu _).mpr ⟨hy,miss _ hy s⟩⟩
  obtain ⟨O,op,eo⟩ := h.one_open si hi opn
  have small : ¬ M.AE I (h.space I h.tape) (fun x => M.E x.val O) := by
    intro ae
    obtain ⟨k,hk,big⟩ := large
    obtain ⟨P,cp,hit⟩ := ae k hk
    obtain ⟨Q,cq,eq⟩ := h.square_to_one si sg cp
    obtain ⟨r,hr,rk,rq⟩ := big Q cq
    obtain ⟨x,fx,all⟩ := h.const_fun I hr
    rcases hit ⟨x,h.space_iff.mpr fx⟩ with a|b
    · obtain ⟨_,t,it,tu⟩ := (eo _).mp a
      exact ((eu _).mp tu).2 (h.app_unique fx (all _ hi) it ▸ rk)
    obtain ⟨_,t,it,tq⟩ := (eq _).mp b
    exact rq (h.app_unique fx it (all _ hi) ▸ tq)
  obtain ⟨n,C,P,hn,ck,cp,hit⟩ := h.coin_density si op small
  let R := h.space I h.tape
  let p := fun k => ∃ W, M.CostCover I R (M.succ k) W ∧
    ∀ w, M.E w R → ¬ M.E w W → ∀ t, M.App w i t → Edited (M:=M) K t
  have fo : M.FO p := by
    unfold p
    apply FO.ex
    apply FO.and
    · exact FO.subst₂ (p := M.CostCover I R) (M.cost_fo I R) (.succ (.prev .root)) .last
    · unfold Edited; zf_form
  have zero : p M.zero := by
    refine ⟨P,cp,h.edit_push si sg hn ck hit ?_⟩
    intro w hw no t wt
    have tk : M.E t K := Classical.byContradiction fun f =>
      no ((eo _).mpr ⟨hw,t,wt,(eu _).mpr ⟨(h.app_mem (h.space_iff.mp hw) wt).2,f⟩⟩)
    exact ⟨_,_,h.ind.1,tk,fun _ _ _ _ => Iff.rfl⟩
  intro k hk
  have step (l) (hl : M.E l M.N) (ih : p l) : p (M.succ l) := by
    obtain ⟨W,cw,all⟩ := ih
    obtain ⟨m,B,V',hm,cb,cv,ev⟩ := h.coin_gain si hl cw
    exact ⟨V',cv,h.edit_push si sg hm cb ev all⟩
  obtain ⟨W,cw,all⟩ := h.nat_ind p fo zero step hk
  obtain ⟨Q,cq,eq⟩ := h.square_to_one si sg cw
  refine ⟨Q,h.cap_smaller cq (fun _ e => h.succ.mpr (.inl e)) (h.cap_open cq) (fun _ e => e),?_⟩
  intro r hr no
  obtain ⟨x,fx,ex⟩ := h.const_fun I hr
  apply all x (h.space_iff.mpr fx) _ _ (ex _ hi)
  intro xw
  obtain ⟨_,t,it,tq⟩ := (eq _).mp xw
  exact no (h.app_unique fx it (ex _ hi) ▸ tq)

end
end IU872.ZF.Ops.Model

