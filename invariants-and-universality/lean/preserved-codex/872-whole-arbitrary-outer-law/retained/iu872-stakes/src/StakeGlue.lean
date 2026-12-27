import StakeSquare

/-! To assemble the local injections, choose one graph per word by
induction on the internal word set. No selection on external indices or
on arbitrary families is involved. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {H X Y A n p F G B x y w z : V}
include h

private theorem st_adjoin (F x y : V) :
    ∃ G, ∀ u v, M.App G u v ↔ M.App F u v ∨ u = x ∧ v = y := by
  let L := M.pair (M.op x y) (M.op x y)
  refine ⟨M.union (M.pair F L),?_⟩
  intro u v
  unfold App
  rw [h.union]
  constructor
  · rintro ⟨t,e,f⟩
    rcases h.pair.mp e with rfl|rfl
    · exact .inl f
    · exact .inr (h.op_inj.mp ((h.pair.mp f).elim id id))
  · rintro (e|⟨rfl,rfl⟩)
    · exact ⟨F,h.pair.mpr (.inl rfl),e⟩
    · exact ⟨L,h.pair.mpr (.inr rfl),h.pair.mpr (.inl rfl)⟩

theorem st_select (fin : h.DFin H) (P : V → V → Prop)
    (fo : M.FO (fun t : V × V => P t.1 t.2))
    (each : ∀ x, M.E x H → ∃ y, P x y) :
    ∃ F, ∀ x, M.E x H → ∃ y, P x y ∧ M.App F x y ∧ ∀ z, M.App F x z → z = y := by
  let test := fun A => M.Sub A H → ∃ F, (∀ x y, M.App F x y → M.E x A) ∧
    ∀ x, M.E x A → ∃ y, P x y ∧ M.App F x y ∧ ∀ z, M.App F x z → z = y
  have form : M.FO test := by
    unfold test
    apply FO.imp
    · unfold Sub; zf_form
    apply FO.ex
    apply FO.and
    · zf_form
    apply FO.all
    apply FO.imp
    · zf_form
    apply FO.ex
    exact .and (FO.subst₂ (p := P) fo (.prev .last) .last) (by zf_form)
  have good : test H := by
    refine h.df_ind fin test form (fun _ => ⟨M.zero,
      fun _ _ e => (h.empty e).elim,fun _ e => (h.empty e).elim⟩) ?_
    intro A x B ih fresh plus sub
    obtain ⟨F,typed,old⟩ := ih (fun _ u => sub _ ((plus _).mpr (.inl u)))
    obtain ⟨y,py⟩ := each _ (sub _ ((plus _).mpr (.inr rfl)))
    obtain ⟨G,e⟩ := h.st_adjoin F x y
    refine ⟨G,fun u v t => (plus _).mpr (((e _ _).mp t).imp (typed _ _) And.left),?_⟩
    intro u hu
    rcases (plus _).mp hu with a|rfl
    · obtain ⟨v,pv,uv,det⟩ := old _ a
      refine ⟨v,pv,(e _ _).mpr (.inl uv),?_⟩
      exact fun z t => det _ (((e _ _).mp t).resolve_right (fun r => fresh (r.1 ▸ a)))
    · exact ⟨y,py,(e _ _).mpr (.inr ⟨rfl,rfl⟩),
        fun _ t => (((e _ _).mp t).resolve_left (fun u => fresh (typed _ _ u))).2⟩
  obtain ⟨F,_,all⟩ := good (fun _ e => e)
  exact ⟨F,all⟩

def Routes (M : Ops V) (X Y p g : V) :=
  (∀ i j k, M.App X p i → M.E j M.two → M.E k M.two →
    ∃ z, M.App g (M.op (M.op i j) k) z ∧ ∀ w, M.App g (M.op (M.op i j) k) w → w = z) ∧
  (∀ i z, M.App g i z → M.E z Y ∧ ∃ q a, z = M.op q a ∧ M.Sub p q) ∧
  ∀ x y z, M.App g x z → M.App g y z → x = y

theorem st_glue (hn : M.E n M.N)
    (sx : ∀ z, M.E z X → ∃ p i, z = M.op p i ∧ M.IsFun p n M.two)
    (sy : ∀ z, M.E z Y → ∃ p i, z = M.op p i ∧ M.IsFun p (M.succ n) M.two)
    (each : ∀ p, M.IsFun p n M.two → ∃ g, Routes M X Y p g) :
    Room M (h.Tag (h.Tag X)) Y := by
  obtain ⟨F,all⟩ := h.st_select (h.df_space (h.df_nat hn)) (Routes M X Y)
    (by unfold Routes Sub; zf_form) (fun _ e => each _ (h.space_iff.mp e))
  have sel (p i j k) (ht : M.E (M.op (M.op (M.op p i) j) k) (h.Tag (h.Tag X))) :
      M.IsFun p n M.two ∧ M.App X p i ∧ M.E j M.two ∧ M.E k M.two := by
    obtain ⟨e,hk⟩ := h.op_mem.mp ht
    obtain ⟨a,hj⟩ := h.op_mem.mp e
    obtain ⟨_,_,eq,fp⟩ := sx _ a
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    exact ⟨fp,a,hj,hk⟩
  let P := fun x y => ∃ p i j k g, x = M.op (M.op (M.op p i) j) k ∧
    M.App F p g ∧ M.App g (M.op (M.op i j) k) y
  apply h.room_rel P (by unfold P; zf_form)
  · intro x hx
    obtain ⟨t,k,ht,hk,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨u,j,hu,hj,rfl⟩ := h.prod_iff.mp ht
    obtain ⟨p,i,rfl,fp⟩ := sx _ hu
    obtain ⟨g,r,fg,det⟩ := all _ (h.space_iff.mpr fp)
    obtain ⟨z,gz,unique⟩ := r.1 _ _ _ hu hj hk
    refine ⟨z,(r.2.1 _ _ gz).1,⟨_,_,_,_,_,rfl,fg,gz⟩,?_⟩
    rintro w _ ⟨_,_,_,_,_,eq,ff,v⟩
    simp only [h.op_inj] at eq
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := eq
    exact unique _ (det _ ff ▸ v)
  · rintro _ _ z hx hu ⟨p,i,j,k,g,rfl,fg,gz⟩ ⟨q,l,m,r,f,rfl,ff,fz⟩
    have fp := (sel _ _ _ _ hx).1
    have fq := (sel _ _ _ _ hu).1
    obtain ⟨a,ra,_,da⟩ := all _ (h.space_iff.mpr fp)
    obtain ⟨b,rb,_,db⟩ := all _ (h.space_iff.mpr fq)
    obtain rfl := da _ fg
    obtain rfl := db _ ff
    obtain ⟨hz,u,t,rfl,pu⟩ := ra.2.1 _ _ gz
    obtain ⟨_,_,_,e,qu⟩ := rb.2.1 _ _ fz
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    obtain ⟨_,_,eq,fu⟩ := sy _ hz
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    obtain rfl := h.dprice_sub_eq fp fq fu pu qu
    obtain rfl := da _ ff
    have same := ra.2.2 _ _ _ gz fz
    simp only [h.op_inj] at same
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := same
    rfl

end
end IU872.ZF.Ops.Model

