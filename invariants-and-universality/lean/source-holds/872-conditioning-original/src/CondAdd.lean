import CondCompare

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 12000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d e f g i j k l n m z p q r s t u v w x y : BN M}
local infixl:70 " ⊠ " => h.vmul
local instance : Std.Associative h.stakeAdd := ⟨h.st_assoc⟩
local instance : Std.Commutative h.stakeAdd := ⟨h.st_comm⟩
local instance : Std.Associative h.vmul := ⟨h.vm_assoc⟩
local instance : Std.Commutative h.vmul := ⟨h.vm_comm⟩
local instance : Trans (stakeLe (M:=M)) (stakeLe (M:=M)) (stakeLe (M:=M)) := ⟨st_trans⟩
variable {A B C D F G H I K L O Q R X Y U W J T P E' Z' : V}
include h


theorem cc_four (ready : h.CReady) (sa : M.Sub A h.tape) (sb : M.Sub B h.tape)
    (sc : M.Sub C h.tape) (sd : M.Sub D h.tape) (k : BN M) :
    ∃ O, ∃ n : BN M, ∃ U W X Y, h.PrefixCap k.val h.tape O ∧ h.CRead O A n U ∧
      h.CRead O B n W ∧ h.CRead O C n X ∧ h.CRead O D n Y := by
  obtain ⟨P,n,U,W,cp,ra,rb⟩ := h.cc_both ready sa sb (S k)
  obtain ⟨Q,m,X,Y,cq,rc,rd⟩ := h.cc_both ready sc sd (S k)
  obtain ⟨O,co,po,qo⟩ := h.cap_pair k.property cp cq
  have le : m ≼ n ⊞ m := by rw [h.st_comm]; exact h.st_grow _ _
  obtain ⟨U',u⟩ := h.cc_read_up ra (h.st_grow n m)
  obtain ⟨W',w⟩ := h.cc_read_up rb (h.st_grow n m)
  obtain ⟨X',x⟩ := h.cc_read_up rc le
  obtain ⟨Y',y⟩ := h.cc_read_up rd le
  exact ⟨_,_,_,_,_,_,co,h.cc_expand u po,h.cc_expand w po,h.cc_expand x qo,h.cc_expand y qo⟩

theorem cc_partition (p : VPart M C A B) (ra : h.CRead O A n U) (rb : h.CRead O B n W) :
    ∃ X Y, ∃ x y : BN M, h.CRead O A n X ∧ VC M X x.val ∧ VC M W y.val ∧
      h.CRead O C n Y ∧ VC M Y (x ⊞ y).val := by
  obtain ⟨X,e⟩ := h.sep U (fun z => ¬ M.E z W) (by zf_form)
  obtain ⟨Y,f⟩ := h.sep (h.space n.val M.two) (fun z => M.E z X ∨ M.E z W) (by zf_form)
  have sx : M.Sub X (h.space n.val M.two) := fun _ v => ra.1 _ ((e _).mp v).1
  have fx := h.df_sub (h.df_space (h.df_nat n.property)) sx
  obtain ⟨x,cx⟩ := h.vc_count fx
  obtain ⟨y,cy⟩ := h.vc_count (h.df_sub (h.df_space (h.df_nat n.property)) rb.1)
  have part : VPart M Y X W :=
    ⟨fun _ => (f _).trans ⟨And.right,fun v => ⟨v.elim (sx _) (rb.1 _),v⟩⟩,
      fun _ v => ((e _).mp v).2⟩
  have rx : h.CRead O A n X := by
    refine ⟨sx,?_⟩
    intro z t fz ht zt no
    rw [e,ra.2 _ _ fz ht zt no,rb.2 _ _ fz ht zt no]
    exact ⟨And.left,fun v => ⟨v,p.2 _ v⟩⟩
  refine ⟨X,Y,x,y,rx,cx,cy,⟨fun _ v => ((f _).mp v).1,?_⟩,h.vc_union fx part cx cy⟩
  intro z t fz ht zt no
  rw [part.1,rx.2 _ _ fz ht zt no,rb.2 _ _ fz ht zt no,p.1]

theorem cc_plus (l : h.CBound (r ⊞ r) a u b v d)
    (g : h.CBound (r ⊞ r) a x b y d) : h.CBound r a (u ⊞ x) b (v ⊞ y) d := by
  have e := h.st_add_le l g
  rw [h.st_swap _ d _ d,← h.vm_dis,← h.vm_dis,h.vm_sum,h.vm_sum,h.vm_sum,h.vm_sum,
    h.st_swap _ _ d d] at e
  rcases h.st_lt_or (r ⊠ b ⊠ (v ⊞ y) ⊞ d) (r ⊠ a ⊠ (u ⊞ x)) with c|c
  · exact (h.st_not c ((h.st_mono _).mp
      (st_trans e ((h.st_left _).mpr (h.st_le c))))).elim
  exact c

theorem cc_add (ready : h.CReady) (sf : M.Sub F h.tape) (sg : M.Sub G h.tape)
    (p : VPart M F A C) (q : VPart M G B D)
    (l : h.CLe a A b B) (g : h.CLe a C b D) : h.CLe a F b G := by
  apply h.cc_intro
  intro r k
  let t := h.cprice (r ⊞ r) a b
  have kt : t ≼ k ⊞ t := by rw [h.st_comm]; exact h.st_grow _ _
  obtain ⟨O,n,U,W,X,Y,cap,ra,rb,rc,rd⟩ := h.cc_four ready
    (A:=A) (B:=B) (C:=C) (D:=D)
    (fun _ e => sf _ ((p.1 _).mpr (.inl e))) (fun _ e => sg _ ((q.1 _).mpr (.inl e)))
    (fun _ e => sf _ ((p.1 _).mpr (.inr e))) (fun _ e => sg _ ((q.1 _).mpr (.inr e))) (k ⊞ t)
  obtain ⟨d,cd⟩ := h.vc_count (h.df_space (h.df_nat n.property))
  obtain ⟨U',P,u,x,ru,cu,cx,rp,cp⟩ := h.cc_partition p ra rc
  obtain ⟨W',Q,v,y,rw,cv,cy,rq,cq⟩ := h.cc_partition q rb rd
  have c := h.cc_weaken cap kt
  exact ⟨_,_,_,_,_,_,_,h.cc_weaken cap (h.st_grow _ _),cd,rp,cp,rq,cq,h.cc_plus
    (l _ _ _ _ _ _ _ _ c cd ru cu rw cv) (g _ _ _ _ _ _ _ _ c cd rc cx rd cy)⟩


theorem cc_clopen (ra : h.CRead M.zero A n U) (cu : VC M U u.val)
    (rb : h.CRead M.zero B n W) (cv : VC M W v.val) :
    h.CLe a A b B ↔ a ⊠ u ≼ b ⊠ v := by
  obtain ⟨d,cd⟩ := h.vc_count (h.df_space (h.df_nat n.property))
  constructor
  · intro l
    have e := l (S d) _ _ _ _ _ _ _ (h.cap_nothing _) cd ra cu rb cv
    unfold CBound at e
    rw [h.vm_assoc,h.vm_assoc,h.vm_comm (S d),h.vm_comm (S d)] at e
    rcases h.st_lt_or (b ⊠ v) (a ⊠ u) with w|w
    · have step := h.vm_mono (S d) (h.st_sle.mpr w)
      rw [h.vm_ss] at step
      exact (h.st_not (h.st_lts.mpr (fun _ z => z) : d ≺ S d)
        ((h.st_left _).mp (st_trans step e))).elim
    exact w
  intro e
  apply h.cc_intro
  intro r k
  refine ⟨_,_,_,_,_,_,_,h.cap_nothing _,cd,ra,cu,rb,cv,?_⟩
  unfold CBound
  rw [h.vm_assoc,h.vm_assoc,h.vm_comm r,h.vm_comm r]
  exact st_trans (h.vm_mono _ e) (h.st_grow _ _)

theorem cc_nil (a b : BN M) : h.CLe a M.zero b M.zero := by
  have r : h.CRead M.zero M.zero Z M.zero :=
    ⟨fun _ x => (h.empty x).elim,fun _ _ _ _ _ _ => ⟨fun x => (h.empty x).elim,fun x => (h.empty x).elim⟩⟩
  exact (h.cc_clopen r h.cc_zero r h.cc_zero).mpr (by rw [h.vm_z,h.vm_z];exact h.st_zle _)

end
end IU872.ZF.Ops.Model
