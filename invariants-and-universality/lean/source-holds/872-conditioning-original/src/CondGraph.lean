import CondGap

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

theorem cc_sum_graph :
    ∃ T, ∀ a b : BN M, ∀ x, M.App T (M.op a.val b.val) x ↔ x = (a ⊞ b).val := by
  obtain ⟨T,_,e⟩ := h.graph (h.prod M.N M.N) M.N
    (fun p x => ∃ a b, p = M.op a b ∧ M.AddTrace a b x) (by unfold AddTrace;zf_form)
  refine ⟨T,?_⟩
  intro a b x
  rw [e,h.op_mem]
  constructor
  · rintro ⟨_,_,_,_,r,t⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp r
    exact h.st_val _ _ t
  rintro rfl
  exact ⟨⟨a.property,b.property⟩,(a ⊞ b).property,_,_,rfl,h.st_trace _ _⟩

theorem cc_mul_graph :
    ∃ T, ∀ a b : BN M, ∀ x, M.App T (M.op a.val b.val) x ↔ x = (a ⊠ b).val := by
  obtain ⟨T,_,e⟩ := h.graph (h.prod M.N M.N) M.N
    (fun p x => ∃ a b, p = M.op a b ∧ M.MulTrace a b x) (by unfold MulTrace AddTrace;zf_form)
  refine ⟨T,?_⟩
  intro a b x
  rw [e,h.op_mem]
  constructor
  · rintro ⟨_,_,_,_,r,t⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp r
    exact h.vm_val _ _ t
  rintro rfl
  exact ⟨⟨a.property,b.property⟩,(a ⊠ b).property,_,_,rfl,h.vm_trace _ _⟩

theorem cc_price_graph :
    ∃ T, ∀ a b r : BN M, ∀ O, M.App T (M.op (M.op a.val b.val) r.val) O ↔
      h.PrefixCap (h.cprice r a b).val h.tape O := by
  obtain ⟨D,d⟩ := h.cap_table
  obtain ⟨P,p⟩ := h.cc_sum_graph
  obtain ⟨Q,q⟩ := h.cc_mul_graph
  obtain ⟨T,_,e⟩ := h.graph (h.prod (h.prod M.N M.N) M.N) (M.pow h.tape)
    (fun v O => ∃ w r i j l, v = M.op w r ∧ M.App P (M.op r r) i ∧ M.App P w j ∧
      M.App Q (M.op i j) l ∧ M.App D (M.succ l) O) (by zf_form)
  refine ⟨T,?_⟩
  intro a b r O
  rw [e,h.op_mem,h.op_mem]
  constructor
  · rintro ⟨_,_,w,r',i,j,l,u,s,t,m,g⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp u
    rw [(p _ _ _).mp s,(p _ _ _).mp t] at m
    rw [(q _ _ _).mp m] at g
    exact ((d _ _).mp g).2
  intro cap
  exact ⟨⟨⟨a.property,b.property⟩,r.property⟩,h.pow.mpr cap.1,_,_,_,_,_,rfl,(p _ _ _).mpr rfl,
    (p _ _ _).mpr rfl,(q _ _ _).mpr rfl,(d _ _).mpr ⟨(h.cprice r a b).property,cap⟩⟩

theorem cc_read_graph :
    ∃ T, ∀ O, M.Sub O h.tape → ∀ n : BN M, ∀ A, M.Sub A h.tape → ∀ i,
      M.App T (M.op (M.op O n.val) A) i ↔ ∃ U, VC M U i ∧ h.CRead O A n U := by
  obtain ⟨T,_,e⟩ := h.graph (h.prod (h.prod (M.pow h.tape) M.N) (M.pow h.tape)) M.N
    (fun v i => ∃ O n A, v = M.op (M.op O n) A ∧ h.CMeasure O n A i)
    (by unfold CMeasure VC Lists Injects IsFun Sub;zf_form)
  refine ⟨T,?_⟩
  intro O so n A sa i
  rw [e,h.op_mem,h.op_mem,← h.cc_measure n]
  constructor
  · rintro ⟨_,_,_,_,_,r,c⟩
    obtain ⟨l,rfl⟩ := h.op_inj.mp r
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp l
    exact c
  intro c
  have hi : M.E i M.N := by obtain ⟨_,v,_⟩ := c; exact v.1
  exact ⟨⟨⟨h.pow.mpr so,n.property⟩,h.pow.mpr sa⟩,hi,_,_,_,rfl,c⟩

theorem cc_size_graph :
    ∃ T, ∀ n : BN M, ∀ d, M.App T n.val d ↔ VC M (h.space n.val M.two) d := by
  obtain ⟨T,_,e⟩ := h.graph M.N M.N
    (fun n d => ∃ U, (∀ p, M.E p U ↔ M.IsFun p n M.two) ∧ VC M U d)
    (by unfold VC Lists Injects IsFun;zf_form)
  refine ⟨T,?_⟩
  intro n d
  rw [e]
  constructor
  · rintro ⟨_,_,U,r,c⟩
    rwa [show U = h.space n.val M.two from h.ext fun _ => (r _).trans h.space_iff.symm] at c
  exact fun u => ⟨n.property,u.1,_,fun _ => h.space_iff,u⟩


theorem cc_all_graph :
    ∃ T, ∀ a b : BN M, ∀ A B, M.Sub A h.tape → M.Sub B h.tape →
      (M.App T (M.op a.val b.val) (M.op A B) ↔ h.CLe a A b B) := by
  obtain ⟨D,t⟩ := h.cc_price_graph
  obtain ⟨P,p⟩ := h.cc_sum_graph
  obtain ⟨Q,q⟩ := h.cc_mul_graph
  obtain ⟨N,e⟩ := h.cc_size_graph
  obtain ⟨R,f⟩ := h.cc_read_graph
  let L := fun w z => ∀ a b A B r n O d i j, w = M.op a b → z = M.op A B →
    M.E r M.N → M.E n M.N → M.App D (M.op w r) O → M.App N n d →
    M.App R (M.op (M.op O n) A) i → M.App R (M.op (M.op O n) B) j →
    ∃ u v x y l, M.App Q (M.op r a) u ∧ M.App Q (M.op r b) v ∧
      M.App Q (M.op u i) x ∧ M.App Q (M.op v j) y ∧ M.App P (M.op y d) l ∧ M.Sub x l
  obtain ⟨T,_,g⟩ := h.graph (h.prod M.N M.N) (h.prod (M.pow h.tape) (M.pow h.tape)) L
    (by unfold L Sub;zf_form)
  refine ⟨T,?_⟩
  intro a b A B sa sb
  rw [g,h.op_mem,h.op_mem]
  constructor
  · rintro ⟨_,_,cmp⟩ r n d O U W i j co cd ra ci rb cj
    obtain ⟨u,v,x,y,l,ru,rv,ix,jy,yl,xl⟩ := cmp _ _ _ _ _ _ _ _ _ _ rfl rfl
      r.property n.property ((t a b r _).mpr co) ((e n _).mpr cd)
      ((f _ co.1 n _ sa _).mpr ⟨U,ci,ra⟩) ((f _ co.1 n _ sb _).mpr ⟨W,cj,rb⟩)
    rw [(q r a _).mp ru] at ix
    rw [(q r b _).mp rv] at jy
    rw [(q _ j _).mp jy] at yl
    rw [(q _ i _).mp ix,(p _ d _).mp yl] at xl
    exact xl
  intro cmp
  refine ⟨⟨a.property,b.property⟩,⟨h.pow.mpr sa,h.pow.mpr sb⟩,?_⟩
  intro a' b' A' B' r n O d i j wab zab hr hn do' nd ri rj
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp wab
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp zab
  let r' : BN M := ⟨r,hr⟩
  let n'' : BN M := ⟨n,hn⟩
  have co := (t a b r' _).mp do'
  have cd := (e n'' _).mp nd
  obtain ⟨U,ci,ra⟩ := (f _ co.1 n'' _ sa _).mp ri
  obtain ⟨V',cj,rb⟩ := (f _ co.1 n'' _ sb _).mp rj
  exact ⟨_,_,_,_,_,(q r' a _).mpr rfl,(q r' b _).mpr rfl,
    (q _ ⟨i,ci.1⟩ _).mpr rfl,(q _ ⟨j,cj.1⟩ _).mpr rfl,(p _ ⟨d,cd.1⟩ _).mpr rfl,
    cmp _ n'' ⟨d,cd.1⟩ O U V' ⟨i,ci.1⟩ ⟨j,cj.1⟩ co cd ra ci rb cj⟩

end
end IU872.ZF.Ops.Model
