import ReadClear

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {I K L f g : V}

structure TapeLusin (W F : V) : Prop where
  sub : M.Sub W h.tape
  ff : M.IsFun F W h.tape
  pieces : ∀ k, M.E k M.N → ∃ O, h.PrefixCap k h.tape O ∧
    (∀ x, M.E x h.tape → ¬ M.E x O → M.E x W) ∧
    ∀ x u n, M.App F x u → ¬ M.E x O → M.E n M.N → ∃ m, M.E m M.N ∧
      ∀ y v, M.App F y v → ¬ M.E y O → M.Same m x y → M.Same n u v

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
variable {k A G R T D H I a J b q L S U K B : V}


open Ops.Model

theorem extend_reading (si : z.ops.Sub I z.ops.N) {i : V} (sg : ∀ j, E j I ↔ j = i)
    (loc : z.model.LocalRead A G K B)
    (stable : ∀ x y u n, E x z.model.tape → E y z.model.tape → E n z.ops.N →
      (∀ j, E j z.ops.N → ¬ E j n → ∀ b, z.ops.App x j b ↔ z.ops.App y j b) →
      z.ops.App G y u → z.ops.App G x u) :
    ∃ W F, z.model.TapeLusin W F ∧ ∀ x u, z.ops.App F x u → z.ops.App G x u := by
  let h := z.model
  let M := z.ops
  obtain ⟨D,ed⟩ := h.edit_graph K
  obtain ⟨W,ew⟩ := h.sep h.tape (Edited (M:=M) K) (by unfold Edited; zf_form)
  obtain ⟨f,ff,ef⟩ := h.least_map W (fun x c => M.App D c x) (by zf_form) (by
    intro x xw
    obtain ⟨hx,e⟩ := (ew _).mp xw
    obtain ⟨c,t,hc,a⟩ := h.edit_serial loc.closed e
    exact ⟨c,hc,(ed _ _).mpr ⟨hc,hx,t,a⟩⟩)
  have first : h.FirstEdit D f := by
    intro x c a
    obtain ⟨xw,hc⟩ := h.app_mem ff a
    exact ⟨((ew _).mp xw).1,hc,ef _ _ a⟩
  let p := fun x u => ∃ c t, M.App f x c ∧ h.EditAt K c x t ∧ M.App B t u
  have tot (x) (xw : M.E x W) : ∃ u, M.E u h.tape ∧ p x u ∧
      ∀ v, M.E v h.tape → p x v → v = u := by
    obtain ⟨c,_,fc,un⟩ := ff.2 _ xw
    obtain ⟨_,_,t,a⟩ := (ed _ _).mp (ef _ _ fc).1
    obtain ⟨u,hu,tu,_⟩ := loc.function.2 _ a.1
    refine ⟨u,hu,⟨c,t,fc,a,tu⟩,?_⟩
    rintro v _ ⟨c',t',fc',a',tv⟩
    obtain rfl := un _ fc'
    have eq : t = t' := by
      apply h.fun_ext (h.space_iff.mp (loc.closed.1 _ a.1)) (h.space_iff.mp (loc.closed.1 _ a'.1))
      intro j hj b jb
      exact (h.edit_same loc.closed a a' (h.ind.2 _ hj) (fun _ _ _ => Iff.rfl)
        j h.ord_next b).mp jb
    subst t'
    exact h.app_unique loc.function tv tu
  obtain ⟨F,gf,g⟩ := h.function W h.tape p
    (by unfold p EditAt Label DigitsRel Ops.Enc; zf_form) tot
  refine ⟨W,F,⟨fun _ e => ((ew _).mp e).1,gf,?_⟩,?_⟩
  · intro k hk
    have hs := h.ind.2 _ hk
    obtain ⟨P,cp,hit⟩ := h.edited_full si sg loc.closed loc.large _ hs
    obtain ⟨Q,cq,all⟩ := z.clear_all_edits loc.closed ed hs
    obtain ⟨O,co,po,qo⟩ := h.cap_pair hk cp cq
    refine ⟨O,co,fun x hx no => (ew _).mpr ⟨hx,hit _ hx (fun e => no (po _ e))⟩,?_⟩
    intro x u n xu xo hn
    obtain ⟨_,_,c,t,fc,a,tu⟩ := (g _ _).mp xu
    obtain ⟨l,hl,st⟩ := h.first_stable first all fc (fun e => xo (qo _ e))
    obtain ⟨j,hj,near⟩ := loc.continuous _ _ _ tu hn
    obtain ⟨m,hm,lm,jm⟩ := h.take_max hl hj
    refine ⟨m,hm,?_⟩
    intro y v yv yo s
    obtain ⟨_,_,d,r,fd,b,rv⟩ := (g _ _).mp yv
    obtain rfl := st y d fd (fun e => yo (qo _ e)) (same_cut s lm)
    exact near _ _ rv (h.edit_same loc.closed a b hj (same_cut s jm))
  · intro x u xu
    obtain ⟨xw,_,_,t,_,d,tu⟩ := (g _ _).mp xu
    obtain ⟨tk,n,_,enc,_,off⟩ := d
    exact stable _ _ _ _ ((ew _).mp xw).1 (loc.closed.1 _ tk)
      ((h.pairTable_spec _ _ _).mp enc).1 off (loc.correct _ _ tu).2

end
end IU872.ZF.ZFAD

