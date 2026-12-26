import VMark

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


theorem cc_zero : VC M M.zero (Z).val :=
  ⟨h.ind.1,M.zero,⟨⟨fun _ t => (h.empty t).elim,fun _ t => (h.empty t).elim⟩,
      fun _ _ _ t => (h.empty t).elim⟩,fun _ t => (h.empty t).elim⟩

theorem cc_room (ca : VC M A a.val) (cb : VC M B b.val) : Room M A B ↔ a ≼ b := by
  obtain ⟨f,lf⟩ := ca.2
  obtain ⟨g,lg⟩ := cb.2
  exact ⟨fun u => h.ballot_le.mp (h.room_join ⟨f,lf.1⟩
      (h.room_join u (h.coin_inverse lg.1 lg.2))),
    fun u => h.room_join (h.coin_inverse lf.1 lf.2) (h.room_join (h.ballot_le.mpr u) ⟨g,lg.1⟩)⟩

theorem cc_transport (ca : VC M A a.val) (fb : h.DFin B) (P : V → V → Prop)
    (fo : M.FO fun z : V × V => P z.1 z.2)
    (rev : M.FO fun z : V × V => P z.2 z.1)
    (toB : ∀ x, M.E x A → ∃ y, M.E y B ∧ P x y)
    (toA : ∀ y, M.E y B → ∃ x, M.E x A ∧ P x y)
    (fn : ∀ x y z, M.E x A → M.E y B → M.E z B → P x y → P x z → y = z)
    (inj : ∀ x u y, M.E x A → M.E u A → M.E y B → P x y → P u y → x = u) :
    VC M B a.val := by
  obtain ⟨b,cb⟩ := h.vc_count fb
  have ab : Room M A B := by
    apply h.room_rel (fun x y => M.E y B ∧ P x y) (by zf_form; exact fo)
    · intro x hx
      obtain ⟨y,hy,e⟩ := toB _ hx
      exact ⟨y,hy,⟨hy,e⟩,fun z hz f => fn _ _ _ hx hz hy f.2 e⟩
    exact fun _ _ _ hx hu e f => inj _ _ _ hx hu e.1 e.2 f.2
  have ba : Room M B A := by
    apply h.room_rel (fun y x => M.E x A ∧ P x y) (by zf_form; exact rev)
    · intro y hy
      obtain ⟨x,hx,e⟩ := toA _ hy
      exact ⟨x,hx,⟨hx,e⟩,fun u hu f => inj _ _ _ hu hx hy f.2 e⟩
    exact fun _ _ _ hy hz e f => fn _ _ _ e.1 hy hz e.2 f.2
  rw [h.st_antisymm ((h.cc_room ca cb).mp ab) ((h.cc_room cb ca).mp ba)]
  exact cb


theorem cc_prod (fa : h.DFin A) (fb : h.DFin B) (ca : VC M A a.val) (cb : VC M B b.val) :
    VC M (h.prod A B) (a ⊠ b).val := by
  let P := fun U => h.DFin U → ∀ i Y, VC M U i → M.Cross U B Y →
    ∃ j, M.MulTrace b.val i j ∧ VC M Y j
  have extY {U Y} (y : M.Cross U B Y) : Y = h.prod U B :=
    h.ext fun _ => (y _).trans h.prod_iff.symm
  suffices e : P A by
    obtain ⟨j,t,r⟩ := e fa _ _ ca (fun _ => h.prod_iff)
    rw [h.vm_val b a t,h.vm_comm] at r
    exact r
  refine h.df_ind fa P (by unfold P DFin DAdd VC Lists Injects IsFun MulTrace AddTrace Cross; zf_form) ?_ ?_
  · intro _ i Y ci ey
    have eq := h.vc_eq (a:=⟨i,ci.1⟩) ci h.cc_zero
    have eqY : Y = M.zero := h.ext fun z => ⟨fun e => by
      obtain ⟨_,_,t,_⟩ := (ey z).mp e
      exact (h.empty t).elim,fun e => (h.empty e).elim⟩
    rw [show i = (Z).val from congrArg Subtype.val eq,eqY]
    exact ⟨_,h.vm_trace b Z,by rw [h.vm_z]; exact h.cc_zero⟩
  intro U x W ih new add fw i Y ci ey
  have fu := h.df_sub (B:=U) fw (fun y e => (add y).mpr (.inl e))
  obtain ⟨k,ck⟩ := h.vc_count fu
  obtain ⟨f,lf⟩ := ck.2
  have eq := h.vc_eq (a:=⟨i,ci.1⟩) ci (b:=S k) ⟨(S k).property,h.list_add lf new add⟩
  obtain ⟨j,tr,cj⟩ := ih fu _ _ ck (fun _ => h.prod_iff)
  rw [h.vm_val b k tr] at cj
  rw [show i = (S k).val from congrArg Subtype.val eq]
  refine ⟨_,h.vm_trace b (S k),?_⟩
  rw [h.vm_s]
  obtain ⟨H,eH⟩ := h.sep Y (fun z => ∃ y, M.E y B ∧ z = M.op x y) (by zf_form)
  have wx := (add x).mpr (.inr rfl)
  have fh := h.df_sub (B:=H) (show h.DFin Y by rw [extY ey];exact h.df_prod fw fb)
    (fun _ t => ((eH _).mp t).1)
  have ch : VC M H b.val := by
    apply h.cc_transport cb fh (fun y z => z = M.op x y) (by zf_form) (by zf_form)
    · exact fun y e => ⟨_,(eH _).mpr ⟨(ey _).mpr ⟨x,y,wx,e,rfl⟩,y,e,rfl⟩,rfl⟩
    · exact fun _ e => ((eH _).mp e).2
    · exact fun _ _ _ _ _ _ e f => e.trans f.symm
    exact fun _ _ _ _ _ _ e f => (h.op_inj.mp (e.symm.trans f)).2
  refine h.vc_union (h.df_prod fu fb) ⟨?_,?_⟩ cj ch
  · intro z
    constructor
    · intro hz
      obtain ⟨u,v,hu,hv,rfl⟩ := (ey z).mp hz
      rcases (add u).mp hu with u|rfl
      · exact .inl (h.prod_iff.mpr ⟨_,_,u,hv,rfl⟩)
      exact .inr ((eH _).mpr ⟨hz,v,hv,rfl⟩)
    rintro (e|e)
    · obtain ⟨u,v,hu,hv,rfl⟩ := h.prod_iff.mp e
      exact (ey _).mpr ⟨u,v,(add _).mpr (.inl hu),hv,rfl⟩
    exact ((eH _).mp e).1
  intro z e f
  obtain ⟨u,v,hu,_,rfl⟩ := h.prod_iff.mp e
  obtain ⟨w,_,eq⟩ := ((eH _).mp f).2
  exact new ((h.op_inj.mp eq).1 ▸ hu)

end
end IU872.ZF.Ops.Model
