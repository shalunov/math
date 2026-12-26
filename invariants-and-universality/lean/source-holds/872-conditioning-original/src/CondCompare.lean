import CondWeight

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


def CReady := ∀ A, M.Sub A h.tape → ∀ k : BN M,
  ∃ O, ∃ n : BN M, ∃ U, h.PrefixCap k.val h.tape O ∧ h.CRead O A n U

theorem cc_of_closed (cap : h.PrefixCap (S k).val h.tape O) (closed : h.ClosedIn C)
    (out : ∀ x, M.E x h.tape → ¬ M.E x O → (M.E x A ↔ M.E x C)) :
    ∃ P, ∃ n : BN M, ∃ U, h.PrefixCap k.val h.tape P ∧ h.CRead P A n U := by
  obtain ⟨X,e⟩ := h.sep h.tape (fun x => ¬ M.E x C) (by zf_form)
  have ox : h.CapOpen X := by
    apply h.cap_near (fun _ v => ((e _).mp v).1)
    intro x hx
    obtain ⟨tx,nc⟩ := (e x).mp hx
    obtain ⟨n,hn,d⟩ := closed.2 x tx nc
    exact ⟨n,hn,fun _ y s => (e _).mpr ⟨y,d _ y s⟩⟩
  obtain ⟨n,Q,hn,cq,l⟩ := h.coin_approx_prefix ox.1 ox.2 (S k).property
  obtain ⟨P,cp,op,qp⟩ := h.cap_pair k.property cap cq
  obtain ⟨U,f⟩ := h.sep (h.space n M.two) (fun p => ∃ y, M.E y C ∧ M.Sub p y) (by unfold Sub;zf_form)
  refine ⟨P,⟨n,hn⟩,U,cp,fun _ r => ((f _).mp r).1,?_⟩
  intro p x fp hx px np
  rw [out _ hx (fun a => np (op _ a)),f]
  refine ⟨?_,fun xc => ⟨h.space_iff.mpr fp,x,xc,px⟩⟩
  rintro ⟨_,y,yc,py⟩
  apply Classical.byContradiction
  intro nc
  have yx := l x ((e _).mpr ⟨hx,nc⟩) (fun a => np (qp _ a)) y (closed.1 _ yc) p fp px py
  exact ((e _).mp yx).2 yc

theorem cc_both (ready : h.CReady) (sa : M.Sub A h.tape) (sb : M.Sub B h.tape) (k : BN M) :
    ∃ O, ∃ n : BN M, ∃ U W, h.PrefixCap k.val h.tape O ∧ h.CRead O A n U ∧ h.CRead O B n W := by
  obtain ⟨O,n,U,ca,ra⟩ := ready _ sa (S k)
  obtain ⟨P,m,W,cb,rb⟩ := ready _ sb (S k)
  exact h.cc_combine ca ra cb rb

theorem cc_reverse (ready : h.CReady) (sa : M.Sub A h.tape) (sb : M.Sub B h.tape)
    (neg : ¬ h.CLe a A b B) : h.CLe b B a A := by
  apply h.cc_intro
  intro r k
  apply Classical.byContradiction
  intro bad
  apply neg
  intro j n d O U W u v cp cd ra cu rb cv
  let t := h.cprice j a b
  obtain ⟨P,m,X,Y,c,x,y⟩ := h.cc_both ready sa sb (k ⊞ t)
  have fm := h.df_space (h.df_nat m.property)
  obtain ⟨e,ce⟩ := h.vc_count fm
  obtain ⟨p,cx⟩ := h.vc_count (h.df_sub fm x.1)
  obtain ⟨q,cy⟩ := h.vc_count (h.df_sub fm y.1)
  have lt : a ⊠ p ≼ b ⊠ q := by
    rcases h.st_lt_or (b ⊠ q) (a ⊠ p) with l|l
    · apply False.elim
      refine bad ⟨m,e,P,Y,X,q,p,h.cc_weaken c (h.st_grow k t),ce,y,cy,x,cx,?_⟩
      unfold CBound
      rw [h.vm_assoc,h.vm_assoc,h.vm_comm r,h.vm_comm r]
      exact st_trans (h.vm_mono r (h.st_le l)) (h.st_grow _ _)
    exact l
  have kt : t ≼ k ⊞ t := by rw [h.st_comm]; exact h.st_grow _ _
  refine h.cc_compare cp cd ra cu rb cv (h.cc_weaken c kt) ce x cx y cy ?_
  unfold CBound
  rw [h.vm_assoc,h.vm_assoc,h.vm_comm (j ⊞ j),h.vm_comm (j ⊞ j)]
  exact st_trans (h.vm_mono _ lt) (h.st_grow _ _)

theorem cc_total (ready : h.CReady) (sa : M.Sub A h.tape) (sb : M.Sub B h.tape) (a b : BN M) :
    h.CLe a A b B ∨ h.CLe b B a A :=
  (Classical.em (h.CLe a A b B)).imp_right (h.cc_reverse ready sa sb)

theorem cc_limit (ready : h.CReady) (approx : ∀ k : BN M, ∃ P X Y,
    h.PrefixCap k.val h.tape P ∧ M.Sub X h.tape ∧ M.Sub Y h.tape ∧ h.CLe a X b Y ∧
    ∀ z, M.E z h.tape → ¬ M.E z P → (M.E z A ↔ M.E z X) ∧ (M.E z B ↔ M.E z Y)) :
    h.CLe a A b B := by
  apply h.cc_intro
  intro r k
  obtain ⟨P,X,Y,cp,sx,sy,cmp,out⟩ := approx (S k)
  let t := h.cprice r a b
  obtain ⟨Q,n,U,W,cq,x,y⟩ := h.cc_both ready sx sy (S k ⊞ t)
  have fm := h.df_space (h.df_nat n.property)
  obtain ⟨d,cd⟩ := h.vc_count fm
  obtain ⟨u,cu⟩ := h.vc_count (h.df_sub fm x.1)
  obtain ⟨v,cv⟩ := h.vc_count (h.df_sub fm y.1)
  have kt : t ≼ S k ⊞ t := by rw [h.st_comm]; exact h.st_grow _ _
  obtain ⟨O,co,po,qo⟩ := h.cap_pair k.property cp (h.cc_weaken cq (h.st_grow _ _))
  refine ⟨n,d,O,U,W,u,v,co,cd,⟨x.1,?_⟩,cu,⟨y.1,?_⟩,cv,
    cmp _ _ _ _ _ _ _ _ (h.cc_weaken cq kt) cd x cu y cv⟩
  · intro p z fp hz pz nz
    exact ((h.cc_expand x qo).2 p z fp hz pz nz).trans (out _ hz (fun a => nz (po _ a))).1.symm
  intro p z fp hz pz nz
  exact ((h.cc_expand y qo).2 p z fp hz pz nz).trans (out _ hz (fun a => nz (po _ a))).2.symm


end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
theorem comparison_ready {V : Type u} {E : V → V → Prop} (z : ZFAD E) : z.model.CReady := by
  intro A sa k
  obtain ⟨C,O,c,cap,out⟩ := z.closed_label sa (z.model.bs k).property
  exact z.model.cc_of_closed cap c out
end IU872.ZF.ZFAD
