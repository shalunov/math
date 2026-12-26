import CondContinuity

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


variable {i' j' m' n' x' y' z' u' v' : V}

variable {R' W' : V}

theorem cc_limit_graph (R D : V) (m : BN M) :
    ∃ T, ∀ l t : BN M, ∀ x, M.E x h.tape →
      (M.App T (M.op l.val t.val) x ↔ h.CLimit R D x m l t) := by
  obtain ⟨J,f⟩ := h.cc_mul_graph
  let P := fun p x => ∃ l t G b c, p = M.op l t ∧ M.E b M.N ∧ M.App J (M.op t t) c ∧
      M.Sub b c ∧ M.App G l b ∧ h.CLog R D x m.val t l G
  obtain ⟨T,_,e⟩ := h.graph (h.prod M.N M.N) h.tape P (by
    unfold P CLog CTrim Sub IsFun AddTrace MulTrace
    zf_form)
  refine ⟨T,?_⟩
  intro l t x hx
  rw [e]
  constructor
  · rintro ⟨_,_,_,_,G,b,c,p,hb,q,s,u,v⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp p
    rw [(f t t c).mp q] at s
    exact ⟨G,⟨b,hb⟩,v,u,s⟩
  rintro ⟨G,b,v,u,s⟩
  exact ⟨h.op_mem.mpr ⟨l.property,t.property⟩,hx,_,_,G,_,_,rfl,b.property,(f _ _ _).mpr rfl,s,u,v⟩

theorem cc_scale_graph :
    ∃ H, ∀ i t : BN M, M.App H i.val t.val ↔ h.VScale i t := by
  obtain ⟨J,f⟩ := h.cc_mul_graph
  obtain ⟨H,_,e⟩ := h.graph M.N M.N (fun i t => M.E M.zero t ∧
    ∀ d, M.E d M.N → M.Sub d i → M.E M.zero d → ∃ u, M.E u M.N ∧ M.App J (M.op d u) t)
    (by unfold Sub;zf_form)
  refine ⟨H,?_⟩
  intro i t
  rw [e]
  constructor
  · rintro ⟨_,_,p,r⟩
    refine ⟨p,?_⟩
    intro d le pd
    obtain ⟨u,hu,a⟩ := r _ d.property le pd
    exact ⟨⟨u,hu⟩,Subtype.ext ((f d ⟨u,hu⟩ _).mp a).symm⟩
  intro sc
  refine ⟨i.property,t.property,sc.1,?_⟩
  intro d hd le pd
  obtain ⟨u,v⟩ := sc.2 ⟨d,hd⟩ le pd
  exact ⟨_,u.property,(f _ u _).mpr (congrArg Subtype.val v.symm)⟩

def CFrequent (R D x : V) (m : BN M) :=
  ∀ i : BN M, ∃ l t : BN M, i ≼ l ∧ m ≼ l ∧ h.VScale l t ∧ h.CLimit R D x m l t

def CBad (M : Ops V) (T H m i x : V) :=
  ¬ ∃ l t, M.E l M.N ∧ M.E t M.N ∧ M.Sub i l ∧ M.Sub m l ∧ M.App H l t ∧ M.App T (M.op l t) x

theorem cc_bad_table (R D : V) (m : BN M) :
    ∃ F, (∀ i j x, M.E i M.N → M.E j M.N → M.Sub i j → M.App F i x → M.App F j x) ∧
      (∀ i : BN M, ∀ x, M.E x h.tape → (¬ M.App F i.val x ↔
        ∃ l t : BN M, i ≼ l ∧ m ≼ l ∧ h.VScale l t ∧ h.CLimit R D x m l t)) := by
  obtain ⟨T,f⟩ := h.cc_limit_graph R D m
  obtain ⟨H,g⟩ := h.cc_scale_graph
  obtain ⟨F,_,e⟩ := h.graph M.N h.tape (CBad M T H m.val) (by unfold CBad Sub;zf_form)
  refine ⟨F,?_,?_⟩
  · intro i j x _ hj ij xi
    obtain ⟨_,hx,b⟩ := (e _ _).mp xi
    refine (e _ _).mpr ⟨hj,hx,?_⟩
    rintro ⟨l,t,hl,ht,jl,ml,r⟩
    exact b ⟨l,t,hl,ht,(fun _ v => jl _ (ij _ v)),ml,r⟩
  intro i x hx
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    refine no ((e _ _).mpr ⟨i.property,hx,?_⟩)
    rintro ⟨l,t,hl,ht,il,ml,r,q⟩
    exact bad ⟨⟨l,hl⟩,⟨t,ht⟩,il,ml,(g _ _).mp r,(f ⟨l,hl⟩ ⟨t,ht⟩ _ hx).mp q⟩
  rintro ⟨l,t,il,ml,r,q⟩ a
  exact ((e _ _).mp a).2.2 ⟨_,_,l.property,t.property,il,ml,(g _ _).mpr r,(f _ _ _ hx).mpr q⟩

theorem cc_individual (w : ∀ l : BN M, m ≼ l → ∀ t : BN M, ∃ O,
    h.PrefixCap k.val h.tape O ∧ ∀ x, M.E x h.tape → ¬ M.E x O →
      M.E x W ∧ M.E x W' ∧ h.CLimit R R' x m l t)
    (tab : ∀ i : BN M, ∀ x, M.E x h.tape → (¬ M.App F i.val x ↔
      ∃ l t : BN M, i ≼ l ∧ m ≼ l ∧ h.VScale l t ∧ h.CLimit R R' x m l t))
    (i : BN M) : ∃ O, h.PrefixCap k.val h.tape O ∧
      ∀ x, M.E x h.tape → ¬ M.E x O → ¬ M.App F i.val x := by
  have ml : m ≼ m ⊞ i := h.st_grow _ _
  have il : i ≼ m ⊞ i := by rw [h.st_comm];exact h.st_grow _ _
  obtain ⟨t,sc⟩ := h.vs_exists (m ⊞ i)
  obtain ⟨O,c,v⟩ := w _ ml t
  exact ⟨O,c,fun x hx no => (tab i x hx).mpr ⟨_,_,il,ml,sc,(v _ hx no).2.2⟩⟩

end
end IU872.ZF.Ops.Model
