import CondTables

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

def CObs (M : Ops V) (F m n x y : V) :=
  M.Same m x y ∧ ∃ u v, M.App F x u ∧ M.App F y v ∧ M.Same n u v

def CCell (M : Ops V) (F W m n x C : V) :=
  ∀ y, M.E y C ↔ M.E y W ∧ CObs M F m n x y

def CMeas (M : Ops V) (F W m A : V) :=
  M.Sub A W ∧ ∀ x y u, M.E x A → M.E y W → M.Same m x y →
    M.App F x u → M.App F y u → M.E y A

def CFreq (M : Ops V) (F W m G x : V) :=
  ∀ i, M.E i M.N → ∃ n C, M.E n M.N ∧ M.Sub i n ∧
    CCell M F W m n x C ∧ M.E C G

theorem cc_cell (F W m n x : V) : ∃ C, CCell M F W m n x C :=
  h.sep W (fun y => CObs M F m n x y) (by unfold CObs Same;zf_form)

theorem cc_self (f : M.IsFun F W h.tape) (hx : M.E x' W)
    (c : CCell M F W m' n' x' C) : M.E x' C := by
  obtain ⟨u,_,xu,_⟩ := f.2 _ hx
  exact (c _).mpr ⟨hx,(fun _ _ _ => Iff.rfl),u,u,xu,xu,fun _ _ _ => Iff.rfl⟩

omit h in
theorem cc_flip (e : CObs M F m' n' x' y') : CObs M F m' n' y' x' := by
  obtain ⟨s,u,v,a,b,t⟩ := e
  exact ⟨same_flip s,v,u,b,a,same_flip t⟩

theorem cc_follow (f : M.IsFun F W h.tape)
    (e : CObs M F m' n' x' y') (t : CObs M F m' n' y' z') : CObs M F m' n' x' z' := by
  obtain ⟨s,u,v,a,b,l⟩ := e
  obtain ⟨r,w,q,c,d,p⟩ := t
  obtain rfl := h.app_unique f b c
  exact ⟨same_join s r,u,q,a,d,same_join l p⟩

theorem cc_nested (f : M.IsFun F W h.tape) (ij : M.Sub i' j')
    (c : CCell M F W m' i' x' C) (d : CCell M F W m' j' y' D)
    (zc : M.E z' C) (zd : M.E z' D) : M.Sub D C := by
  intro p hp
  obtain ⟨pw,r⟩ := (d _).mp hp
  obtain ⟨s,u,v,a,b,t⟩ := h.cc_follow f (cc_flip ((d _).mp zd).2) r
  exact (c _).mpr ⟨pw,h.cc_follow f ((c _).mp zc).2 ⟨s,u,v,a,b,same_cut t ij⟩⟩

theorem cc_freq_meas (f : M.IsFun F W h.tape) (m G : V) :
    ∃ H, CMeas M F W m H ∧ ∀ x, M.E x H ↔ M.E x W ∧ CFreq M F W m G x := by
  obtain ⟨H,e⟩ := h.sep W (CFreq M F W m G) (by unfold CFreq CCell CObs Sub Same;zf_form)
  refine ⟨H,⟨fun _ x => ((e _).mp x).1,?_⟩,e⟩
  intro x y u hx hy s a b
  refine (e _).mpr ⟨hy,?_⟩
  intro i hi
  obtain ⟨n,C,hn,l,c,g⟩ := ((e _).mp hx).2 i hi
  refine ⟨n,C,hn,l,?_,g⟩
  intro z
  rw [c]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨t,v,w,xv,zw,e⟩
    exact ⟨same_join (same_flip s) t,u,w,b,zw,by
      rwa [h.app_unique f a xv]⟩
  rintro ⟨t,v,w,yv,zw,e⟩
  exact ⟨same_join s t,u,w,a,zw,by rwa [h.app_unique f b yv]⟩


def CPool (M : Ops V) (F W m K A G H : V) :=
  ∀ C, M.E C H ↔ M.E C G ∧ (∀ x, M.E x C → M.E x K → M.E x A) ∧
    ∃ i x, M.E i M.N ∧ CCell M F W m i x C

theorem cc_pool (F W m K A G : V) : ∃ H, CPool M F W m K A G H :=
  h.sep G (fun C => (∀ x, M.E x C → M.E x K → M.E x A) ∧
    ∃ i x, M.E i M.N ∧ CCell M F W m i x C) (by unfold CCell CObs Same;zf_form)

theorem cc_first (f : M.IsFun F W h.tape) (pool : CPool M F W m' K A G H) :
    ∃ L, M.Sub L H ∧ (∀ C D x, M.E C L → M.E D L → M.E x C → M.E x D → C = D) ∧
      ∀ C x, M.E C H → M.E x C → ∃ D, M.E D L ∧ M.Sub C D := by
  obtain ⟨L,e⟩ := h.sep H (fun C => ∀ D, M.E D H → M.Sub C D → M.Sub D C)
    (by unfold Sub;zf_form)
  refine ⟨L,(fun _ l => ((e _).mp l).1),?_,?_⟩
  · intro C D x l r xc xd
    obtain ⟨ch,cm⟩ := (e _).mp l
    obtain ⟨dh,dm⟩ := (e _).mp r
    obtain ⟨i,u,hi,c⟩ := ((pool _).mp ch).2.2
    obtain ⟨j,v,hj,d⟩ := ((pool _).mp dh).2.2
    rcases h.st_lt_or ⟨i,hi⟩ ⟨j,hj⟩ with t|t
    · have dc := h.cc_nested f (h.st_le t) c d xc xd
      exact h.ext fun _ => ⟨dm C ch dc _,dc _⟩
    have cd := h.cc_nested f t d c xd xc
    exact h.ext fun _ => ⟨cd _,cm D dh cd _⟩
  intro C x ch xc
  obtain ⟨i,u,hi,c⟩ := ((pool _).mp ch).2.2
  let P := fun j => ∃ D v, M.E D H ∧ M.E x D ∧ CCell M F W m' j v D
  obtain ⟨j,hj,⟨D,v,dh,xd,d⟩,least⟩ := h.cap_min P (by unfold P CCell CObs Same;zf_form)
    ⟨i,hi,C,u,ch,xc,c⟩
  have le {U w l} (hl : M.E l M.N) (uh : M.E U H) (xu : M.E x U)
      (r : CCell M F W m' l w U) : M.Sub U D := by
    rcases h.st_lt_or ⟨l,hl⟩ ⟨j,hj⟩ with t|t
    · exact (least l t ⟨U,w,uh,xu,r⟩).elim
    exact h.cc_nested f t d r xd xu
  refine ⟨D,(e _).mpr ⟨dh,?_⟩,le hi ch xc c⟩
  intro U uh du
  obtain ⟨l,w,hl,r⟩ := ((pool _).mp uh).2.2
  exact le hl uh (du _ xd) r

end
end IU872.ZF.Ops.Model
