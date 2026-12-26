import CondWalk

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

variable {W' P' R' K' N : V}

theorem cc_horizon (f : h.CForecast F W L R K) (g : h.CForecast G W' L R' K')
    (all : h.CPredict F G W W' L R R') (k : BN M) :
    ∃ m : BN M, ∀ l : BN M, m ≼ l → ∀ t : BN M, ∃ O,
      h.PrefixCap k.val h.tape O ∧ ∀ x, M.E x h.tape → ¬ M.E x O →
        M.E x W ∧ M.E x W' ∧ h.CLimit R R' x m l t := by
  obtain ⟨m,p⟩ := all (S k)
  refine ⟨m,?_⟩
  intro l ml t
  obtain ⟨z,mz⟩ := h.st_diff ml
  obtain ⟨I,C,J,P,P',fi,_,panel,panel',runs⟩ := p l t
  obtain ⟨i,ci⟩ := h.vc_count (h.cc_tests fi l)
  obtain ⟨v,cv⟩ := h.vc_count (h.df_space (h.df_nat (S (S k)).property))
  let r := S (v ⊠ S i)
  have ri : v ⊠ S i ≼ r := h.st_le (h.st_lts.mpr (fun _ v => v))
  have pr : Z ≺ r := h.st_lts.mpr (h.st_zle _)
  obtain ⟨n,d,s,B,D,O,Q,H,T,L',K'',B',ln,cd,sc,co,b,a,fit,fit',clock,_,quotes,_,step,_,live⟩ :=
    runs r z
  obtain ⟨X,cx,wide⟩ := h.cc_wide b fi ln ci cd cv ri
  obtain ⟨Y,cy,wide'⟩ := h.cc_wide a fi ln ci cd cv ri
  obtain ⟨U,cu,xu,yu⟩ := h.cap_pair (S k).property cx cy
  obtain ⟨V',c,o,u⟩ := h.cap_pair k.property co cu
  refine ⟨V',c,?_⟩
  intro x hx no
  obtain ⟨p,fp,px⟩ := h.dyadic_restrict (h.nat_props n.property).1 (h.space_iff.mp hx)
  obtain ⟨nb,_,j,A,Z',_,ja,jz,pa,pz,lx⟩ := live x p hx (fun v => no (o _ v)) fp px
  have ij := (b.readback _ _ _ _ ja fp hx px nb).mp pa
  have ij' := (a.readback _ _ _ _ jz fp hx px nb).mp pz
  have xw := (panel.typed _ _ ij).2
  have xy := (panel'.typed _ _ ij').2
  have w := wide x p _ _ hx (fun v => no (u _ (xu _ v))) px ja pa
  have w' := wide' x p _ _ hx (fun v => no (u _ (yu _ v))) px jz pz
  have walk := h.cc_walker pr ln b a ja jz fit fit' w w' hx nb pa pz px clock quotes step
    (fun j hj => by obtain ⟨_,y,_,v⟩ := f.grid _ hj t x xw; exact ⟨y,v⟩)
    (fun j hj => by obtain ⟨_,y,_,v⟩ := g.grid _ hj t x xy; exact ⟨y,v⟩)
  exact ⟨xw,xy,h.cc_finish walk sc.1 (h.cc_init_slice b (st_trans ml ln) hx ij panel.past ja)
    (h.cc_init_slice a (st_trans ml ln) hx ij' panel'.past jz) mz lx⟩

def CHorizon (W W' R R' : V) :=
  ∀ k : BN M, ∃ m : BN M, ∀ l : BN M, m ≼ l → ∀ t : BN M, ∃ O,
    h.PrefixCap k.val h.tape O ∧ ∀ x, M.E x h.tape → ¬ M.E x O →
      M.E x W ∧ M.E x W' ∧ h.CLimit R R' x m l t


end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u

theorem conditional_square_bound {V : Type u} {E : V → V → Prop} (z : ZFAD E) {F G W Y : V}
    (f : z.model.TapeLusin W F) (g : z.model.TapeLusin Y G)
    (eq : ∀ x u v, z.ops.App F x u → z.ops.App G x v → z.model.SameDegree u v) :
    ∃ L R K S J, z.model.CBits L ∧ z.model.CForecast F W L R K ∧
      z.model.CForecast G Y L S J ∧ z.model.CHorizon W Y R S := by
  obtain ⟨L,R,K,S,J,b,c,d,p⟩ := z.conditional_maximal f g eq
  exact ⟨L,R,K,S,J,b,c,d,z.model.cc_horizon c d p⟩

end IU872.ZF.ZFAD
