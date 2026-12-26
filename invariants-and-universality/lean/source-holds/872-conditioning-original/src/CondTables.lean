import CondAdd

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


theorem cc_cost (a : BN M) : ∃ T, ∀ r u : BN M, ∀ v,
    M.App T r.val (M.op u.val v) ↔ v = (r ⊠ a ⊠ u).val := by
  obtain ⟨T,_,et⟩ := h.graph M.N (h.prod M.N M.N) (fun r p =>
    ∃ u v j, p = M.op u v ∧ M.MulTrace r a.val j ∧ M.MulTrace j u v)
    (by unfold MulTrace AddTrace;zf_form)
  refine ⟨T,?_⟩
  intro r u v
  rw [et,h.op_mem]
  constructor
  · rintro ⟨_,_,x,y,j,eq,m,n⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    rw [h.vm_val r a m] at n
    exact h.vm_val _ _ n
  rintro rfl
  exact ⟨r.property,⟨u.property,(r ⊠ a ⊠ u).property⟩,_,_,_,rfl,h.vm_trace _ _,h.vm_trace _ _⟩

theorem cc_cap_table (a b : BN M) :
    ∃ T, ∀ r : BN M, ∀ O, M.App T r.val O ↔ h.PrefixCap (h.cprice r a b).val h.tape O := by
  obtain ⟨D,e⟩ := h.cap_table
  obtain ⟨T,_,et⟩ := h.graph M.N (M.pow h.tape) (fun r O =>
    ∃ i j, M.AddTrace r r i ∧ M.MulTrace i (a ⊞ b).val j ∧ M.App D (M.succ j) O)
    (by unfold MulTrace AddTrace;zf_form)
  refine ⟨T,?_⟩
  intro r O
  rw [et]
  constructor
  · rintro ⟨_,_,i,j,eq,m,o⟩
    rw [h.st_val r r eq] at m
    rw [h.vm_val (r ⊞ r) (a ⊞ b) m] at o
    exact ((e _ _).mp o).2
  intro cap
  exact ⟨r.property,h.pow.mpr cap.1,_,_,h.st_trace _ _,h.vm_trace _ _,
    (e _ _).mpr ⟨(h.cprice r a b).property,cap⟩⟩

def CMeasure (O n A u : V) := ∃ U, VC M U u ∧
  (∀ p, M.E p U → M.IsFun p n M.two) ∧ ∀ p x, M.IsFun p n M.two → M.E x h.tape →
    M.Sub p x → ¬ M.E x O → (M.E p U ↔ M.E x A)

theorem cc_measure (n : BN M) {j : V} :
    h.CMeasure O n.val A j ↔ ∃ U, VC M U j ∧ h.CRead O A n U := by
  constructor
  · rintro ⟨U,c,s,w⟩
    exact ⟨U,c,(fun _ e => h.space_iff.mpr (s _ e)),w⟩
  rintro ⟨U,c,s,w⟩
  exact ⟨U,c,(fun _ e => h.space_iff.mp (s _ e)),w⟩

theorem cc_table (a b : BN M) : ∃ T, ∀ A B, M.Sub A h.tape → M.Sub B h.tape →
    (M.App T A B ↔ h.CLe a A b B) := by
  obtain ⟨D,ed⟩ := h.cc_cap_table a b
  obtain ⟨X,ex⟩ := h.cc_cost a
  obtain ⟨Y,ey⟩ := h.cc_cost b
  let P := fun A B => ∀ r n O U d u v, M.E r M.N → M.E n M.N → M.App D r O →
    (∀ p, M.E p U ↔ M.IsFun p n M.two) → VC M U d →
    h.CMeasure O n A u → h.CMeasure O n B v →
    ∃ i j l, M.App X r (M.op u i) ∧ M.App Y r (M.op v j) ∧ M.AddTrace j d l ∧ M.Sub i l
  obtain ⟨T,_,et⟩ := h.graph (M.pow h.tape) (M.pow h.tape) P (by
    unfold P CMeasure VC Lists Injects IsFun AddTrace Sub
    zf_form)
  refine ⟨T,?_⟩
  intro A B sa sb
  rw [et]
  constructor
  · rintro ⟨_,_,q⟩ r n d O U W u v cap cd ra cu rb cv
    obtain ⟨i,j,l,x,y,s,m⟩ := q _ _ O _ _ _ _ r.property n.property ((ed r _).mpr cap)
      (fun _ => h.space_iff) cd ((h.cc_measure n).mpr ⟨U,cu,ra⟩) ((h.cc_measure n).mpr ⟨W,cv,rb⟩)
    rw [(ex r u i).mp x] at m
    rw [(ey r v j).mp y] at s
    rw [h.st_val (r ⊠ b ⊠ v) d s] at m
    exact m
  intro le
  refine ⟨h.pow.mpr sa,h.pow.mpr sb,?_⟩
  intro r n O U d u v hr hn c e cd ra rb
  have eq : U = h.space n M.two := h.ext (fun _ => (e _).trans h.space_iff.symm)
  subst U
  obtain ⟨A',ca,aa⟩ := (h.cc_measure ⟨n,hn⟩).mp ra
  obtain ⟨B',cb,bb⟩ := (h.cc_measure ⟨n,hn⟩).mp rb
  let r' : BN M := ⟨r,hr⟩
  let u' : BN M := ⟨u,ca.1⟩
  let v' : BN M := ⟨v,cb.1⟩
  exact ⟨_,_,_,(ex r' u' _).mpr rfl,(ey r' v' _).mpr rfl,h.st_trace _ ⟨d,cd.1⟩,
    le r' ⟨n,hn⟩ ⟨d,cd.1⟩ O A' B' u' v' ((ed r' O).mp c) cd aa ca bb cb⟩

end
end IU872.ZF.Ops.Model
