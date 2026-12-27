import ReadShift

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {I K L f g : V}

def Clear (B O c m : V) := ∀ x y, M.E x h.tape → M.E y h.tape → ¬ M.E y O →
  M.Same m x y → M.App B c x → M.App B c y

variable {c : V}
theorem clear_edit (ck : h.ClosedIn K) (graph : h.EditGraph K B)
    (hc : M.E c M.N) (hk : M.E k M.N) :
    ∃ O, h.PrefixCap k h.tape O ∧ ∃ m, M.E m M.N ∧ h.Clear B O c m := by
  obtain ⟨C,ec⟩ := h.sep h.tape (M.App B c) (by zf_form)
  have cc : h.ClosedIn C := h.edits_closed (c:=c) ck (by
    intro t
    rw [ec,graph]
    exact ⟨fun e => e.2.2,fun e => ⟨e.1,hc,e⟩⟩)
  obtain ⟨U,eu⟩ := h.sep h.tape (fun x => ¬ M.App B c x) (by zf_form)
  have opn : h.CapOpen U := by
    refine h.cap_near (fun _ e => ((eu _).mp e).1) ?_
    intro x xu
    obtain ⟨hx,no⟩ := (eu _).mp xu
    obtain ⟨n,hn,w⟩ := cc.2 _ hx (fun e => no ((ec _).mp e).2)
    exact ⟨n,hn,fun _ hy s => (eu _).mpr ⟨hy,fun e => w _ hy s ((ec _).mpr ⟨hy,e⟩)⟩⟩
  obtain ⟨n,O,hn,co,near⟩ := h.coin_approx_prefix opn.1 opn.2 hk
  refine ⟨O,co,n,hn,?_⟩
  intro x y hx hy no s bx
  apply Classical.byContradiction
  intro by'
  obtain ⟨p,fp,px⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp hx)
  have py : M.Sub p y := by
    intro z pz
    obtain ⟨i,v,hi,_,rfl⟩ := fp.1 _ pz
    exact (s i hi v).mp (px _ pz)
  exact ((eu _).mp (near y ((eu _).mpr ⟨hy,by'⟩) no x hx p fp py px)).2 bx

def FirstEdit (B f : V) := ∀ x c, M.App f x c → M.E x h.tape ∧ M.E c M.N ∧
  M.App B c x ∧ ∀ i, M.E i c → ¬ M.App B i x

theorem first_stable (first : h.FirstEdit B f)
    (clear : ∀ c, M.E c M.N → ∃ m, M.E m M.N ∧ h.Clear B O c m)
    (xc : M.App f x c) (xo : ¬ M.E x O) :
    ∃ n, M.E n M.N ∧ ∀ y i, M.App f y i → ¬ M.E y O → M.Same n x y → i = c := by
  obtain ⟨hx,hc,bx,lo⟩ := first _ _ xc
  let p := fun a => ∃ n, M.E n M.N ∧ ∀ j, M.E j a → h.Clear B O j n
  have step (a) (ha : M.E a M.N) (ih : p a) : p (M.succ a) := by
    obtain ⟨n,hn,e⟩ := ih
    obtain ⟨m,hm,d⟩ := clear _ ha
    obtain ⟨l,hl,nl,ml⟩ := h.take_max hn hm
    refine ⟨l,hl,?_⟩
    intro j hj x y xx yy o s
    rcases h.succ.mp hj with ja|rfl
    · exact e _ ja _ _ xx yy o (same_cut s nl)
    exact d _ _ xx yy o (same_cut s ml)
  obtain ⟨n,hn,wn⟩ := h.nat_ind p (by unfold p Clear Same; zf_form)
    ⟨_,h.ind.1,fun _ e => (h.empty e).elim⟩ step (h.ind.2 _ hc)
  refine ⟨n,hn,?_⟩
  intro y i yi yo s
  obtain ⟨hy,hi,by',li⟩ := first _ _ yi
  exact (h.succ.mp ((h.compare_nat hc hi).resolve_left fun a =>
    li _ a (wn _ h.ord_next _ _ hx hy yo s bx))).resolve_left fun e =>
      lo _ e (wn _ (h.succ.mpr (.inl e)) _ _ hy hx xo (same_flip s) by')

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
variable {k A G R T D H I a J b q L S U K B : V}


theorem clear_all_edits (ck : z.model.ClosedIn K) (graph : z.model.EditGraph K B)
    (hk : E k z.ops.N) :
    ∃ O, z.model.PrefixCap k z.model.tape O ∧
      ∀ c, E c z.ops.N → ∃ m, E m z.ops.N ∧ z.model.Clear B O c m := by
  let h := z.model
  let p := fun c O => ∃ m, z.ops.E m z.ops.N ∧ h.Clear B O c m
  obtain ⟨O,co,e⟩ := z.prefix_spill hk p (by unfold p Ops.Model.Clear Ops.Same; zf_form) (by
    intro c j hc s
    obtain ⟨l,hl,_,un⟩ := h.add_total hk hc
    obtain rfl := un _ s
    exact h.clear_edit ck graph hc (h.ind.2 _ hl))
  refine ⟨O,co,?_⟩
  intro c hc
  obtain ⟨_,sub,m,hm,all⟩ := e c hc
  exact ⟨m,hm,fun _ _ hx hy no => all _ _ hx hy (fun a => no (sub _ a))⟩

end
end IU872.ZF.ZFAD

