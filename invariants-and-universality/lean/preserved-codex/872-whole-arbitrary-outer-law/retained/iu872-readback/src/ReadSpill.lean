import ReadHull

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

def DecodeOpen (P O : V) := ∀ t, M.E t O ↔ M.E t h.tape ∧ ∃ x, M.E x P ∧ h.Read M.N t x

theorem decode_open (opn : h.CapOpen O) :
    ∃ P, M.SquareOpen M.N (h.space M.N h.tape) P ∧ h.DecodeOpen P O := by
  obtain ⟨P,sp,ep⟩ := h.coin_core (I:=M.N) (fun _ e => e) opn.1 opn.2
  refine ⟨P,sp,?_⟩
  intro t
  constructor
  · intro to'
    have ht := opn.1 _ to'
    obtain ⟨x,fx,tx⟩ := h.read_array (I:=M.N) (fun _ e => e) ht
    have hx := h.space_iff.mpr fx
    exact ⟨ht,x,(ep _).mpr ⟨hx,fun _ hu ux => h.coin_full_unique ht hu hx tx ux ▸ to'⟩,tx⟩
  · rintro ⟨ht,x,hx,tx⟩
    exact ((ep _).mp hx).2 t ht tx

theorem cap_pair (hk : M.E k M.N)
    (ca : h.PrefixCap (M.succ k) h.tape A) (cb : h.PrefixCap (M.succ k) h.tape B) :
    ∃ P, h.PrefixCap k h.tape P ∧ M.Sub A P ∧ M.Sub B P := by
  have si : M.Sub M.N M.N := fun _ e => e
  obtain ⟨U,cu,eu⟩ := h.coin_project si ca
  obtain ⟨W,cw,ew⟩ := h.coin_project si cb
  obtain ⟨Z,cz,ez⟩ := h.costCover_union si hk cu cw
  obtain ⟨P,cp,ep⟩ := h.coin_lift si cz
  refine ⟨P,cp,?_,?_⟩
  · intro t ht
    have tt := ca.1 _ ht
    obtain ⟨x,fx,tx⟩ := h.read_array si tt
    have hx := h.space_iff.mpr fx
    exact (ep _).mpr ⟨tt,x,(ez _).mpr (.inl ((eu _).mpr ⟨hx,fun _ hu ux =>
      h.coin_full_unique tt hu hx tx ux ▸ ht⟩)),tx⟩
  · intro t ht
    have tt := cb.1 _ ht
    obtain ⟨x,fx,tx⟩ := h.read_array si tt
    have hx := h.space_iff.mpr fx
    exact (ep _).mpr ⟨tt,x,(ez _).mpr (.inr ((ew _).mpr ⟨hx,fun _ hu ux =>
      h.coin_full_unique tt hu hx tx ux ▸ ht⟩)),tx⟩

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
variable {k A G R T D H I a J b q L S U : V}


theorem prefix_spill (hk : E k z.ops.N) (P : V → V → Prop)
    (fo : z.ops.FO (fun a : V × V => P a.1 a.2))
    (ex : ∀ n j, E n z.ops.N → z.ops.AddTrace k n j →
      ∃ O, z.model.PrefixCap (z.ops.succ j) z.model.tape O ∧ P n O) :
    ∃ W, z.model.PrefixCap k z.model.tape W ∧
      ∀ n, E n z.ops.N → ∃ O, z.ops.Sub O W ∧ P n O := by
  let h := z.model
  let M := z.ops
  obtain ⟨T,et⟩ := h.cap_table
  obtain ⟨D,_,ed⟩ := h.graph M.N (M.pow h.tape) P fo
  let R := fun n U => ∃ j O, M.AddTrace k n j ∧ M.App T (M.succ j) O ∧
    M.App D n O ∧ h.DecodeOpen U O
  have tot (n) (hn : E n M.N) : ∃ U, M.SquareOpen M.N (h.space M.N h.tape) U ∧ R n U := by
    obtain ⟨j,hj,sum,_⟩ := h.add_total hk hn
    obtain ⟨O,co,po⟩ := ex n j hn sum
    obtain ⟨U,cu,du⟩ := h.decode_open (h.cap_open co)
    exact ⟨U,cu,j,O,sum,(et _ _).mpr ⟨h.ind.2 _ hj,co⟩,(ed _ _).mpr
      ⟨hn,h.pow.mpr co.1,po⟩,du⟩
  obtain ⟨f,ff,ef⟩ := z.dyadic_choose_opens (I:=M.N) (fun _ e => e) R
    (by unfold R Ops.Model.DecodeOpen Ops.Model.Read Ops.Enc Ops.AddTrace; zf_form) tot
  let S := fun n O => ∃ U, M.App f n U ∧ h.DecodeOpen U O
  have uniq (n) (hn : M.E n M.N) : ∃ O, M.E O (M.pow h.tape) ∧ S n O ∧
      ∀ B, M.E B (M.pow h.tape) → S n B → B = O := by
    obtain ⟨U,_,fu,un⟩ := ff.2 _ hn
    obtain ⟨j,O,_,_,d,du⟩ := ef _ _ fu
    refine ⟨O,((ed _ _).mp d).2.1,⟨U,fu,du⟩,?_⟩
    rintro B _ ⟨W,fw,dw⟩
    obtain rfl := un _ fw
    exact h.ext fun _ => (dw _).trans (du _).symm
  obtain ⟨g,fg,eg⟩ := h.function M.N (M.pow h.tape) S
    (by unfold S Ops.Model.DecodeOpen Ops.Model.Read Ops.Enc; zf_form) uniq
  have each (n O j) (hn : M.E n M.N) (ng : M.App g n O) (sum : M.AddTrace k n j) :
      h.PrefixCap (M.succ j) h.tape O ∧ P n O := by
    obtain ⟨_,_,U,fu,du⟩ := (eg _ _).mp ng
    obtain ⟨l,B,s,t,d,db⟩ := ef _ _ fu
    obtain ⟨_,_,_,un⟩ := h.add_total hk hn
    obtain rfl : j = l := (un _ sum).trans (un _ s).symm
    obtain rfl : B = O := h.ext fun _ => (db _).trans (du _).symm
    exact ⟨((et _ _).mp t).2,((ed _ _).mp d).2.2⟩
  obtain ⟨W,cw,all⟩ := h.prefix_union hk fg (fun _ _ _ a b c => (each _ _ _ a b c).1)
  refine ⟨W,cw,?_⟩
  intro n hn
  obtain ⟨O,_,go,_⟩ := fg.2 _ hn
  obtain ⟨j,_,sum,_⟩ := h.add_total hk hn
  exact ⟨O,all n O go,(each _ _ _ hn go sum).2⟩

end
end IU872.ZF.ZFAD

