import CondRefine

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

theorem cc_series_graph (R D : V) :
    ∃ T, ∀ m : BN M, ∀ x, M.E x h.tape → (M.App T m.val x ↔ h.CSeriesAt R D x m) := by
  obtain ⟨J,f⟩ := h.cc_mul_graph
  let P := fun m x => ∀ l t, M.E l M.N → M.E t M.N → M.Sub m l → M.E M.zero t →
    ∃ G b c, M.E b M.N ∧ M.App J (M.op t t) c ∧
      M.Sub b c ∧ M.App G l b ∧ h.CLog R D x m t l G
  obtain ⟨T,_,e⟩ := h.graph M.N h.tape P (by
    unfold P CLog CTrim Sub IsFun AddTrace MulTrace
    zf_form)
  refine ⟨T,?_⟩
  intro m x hx
  rw [e]
  constructor
  · rintro ⟨_,_,q⟩ l t ml pt
    obtain ⟨G,b,c,hb,p,s,u,v⟩ := q _ _ l.property t.property ml pt
    rw [(f t t c).mp p] at s
    exact ⟨G,⟨b,hb⟩,v,u,s⟩
  intro a
  refine ⟨m.property,hx,?_⟩
  intro l t hl ht ml pt
  obtain ⟨G,b,v,u,s⟩ := a ⟨l,hl⟩ ⟨t,ht⟩ ml pt
  exact ⟨G,_,_,b.property,(f ⟨t,ht⟩ ⟨t,ht⟩ _).mpr rfl,s,u,v⟩

structure CSeries (R D W Y K J A : V) : Prop where
  good : ∀ x, M.E x A ↔ (M.E x K ∧ M.E x J ∧ ∃ m : BN M, h.CSeriesAt R D x m)
  full : h.TapeFull (fun x => M.E x A)
  uniform : ∀ k : BN M, ∃ m : BN M, ∃ O, h.PrefixCap k.val h.tape O ∧
    ∀ x, M.E x h.tape → ¬ M.E x O → M.E x W ∧ M.E x Y ∧ M.E x A ∧ h.CSeriesAt R D x m

end
end IU872.ZF.Ops.Model
