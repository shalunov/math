import CondForecast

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

def CEntry (M : Ops V) (F W R t u n p j : V) :=
  ∃ x, M.E x W ∧ M.App F x u ∧ M.Same n x p ∧ M.App R (M.op (M.op n t) x) j

def CRecords (F W R l : V) (t : BN M) (B J : V) :=
  h.DFin B ∧ M.IsFun J h.tape B ∧
  ∀ u A, M.App J u A → ∀ n p j, M.E n l → M.E p (h.space l M.two) → M.E j (S t).val →
    (M.App A (M.op n p) j ↔ CEntry M F W R t.val u n p j)

theorem cc_records (F W R : V) (hl : M.E n' M.N) (t : BN M) :
    ∃ B J, h.CRecords F W R n' t B J := by
  let X := h.prod (h.prod n' (h.space n' M.two)) (S t).val
  have fx : h.DFin X := h.df_prod (h.df_prod (h.df_nat hl) (h.df_space (h.df_nat hl)))
    (h.df_nat (S t).property)
  let P := fun u z => ∃ n p j, z = M.op (M.op n p) j ∧ CEntry M F W R t.val u n p j
  let Q := fun u A => ∀ z, M.E z A ↔ M.E z X ∧ P u z
  obtain ⟨J,f,e⟩ := h.function h.tape (M.pow X) Q (by unfold Q P CEntry Same;zf_form) (by
    intro u _
    obtain ⟨A,a⟩ := h.sep X (P u) (by unfold P CEntry Same;zf_form)
    exact ⟨A,h.pow.mpr (fun _ z => ((a _).mp z).1),a,fun D _ d =>
      h.ext fun z => (d z).trans (a z).symm⟩)
  refine ⟨_,J,h.df_pow fx,f,?_⟩
  intro u A r n p j hn hp hj
  have mem : M.E (M.op (M.op n p) j) X := h.op_mem.mpr ⟨h.op_mem.mpr ⟨hn,hp⟩,hj⟩
  rw [App,((e _ _).mp r).2.2]
  refine ⟨?_,fun v => ⟨mem,n,p,j,rfl,v⟩⟩
  rintro ⟨_,_,_,_,eq,w⟩
  obtain ⟨q,rfl⟩ := h.op_inj.mp eq
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp q
  exact w

theorem cc_word (hl : M.E n' M.N) (hx : M.E x' h.tape) :
    ∃ p, M.E p (h.space n' M.two) ∧ M.Same n' x' p := by
  have fx := h.space_iff.mp hx
  obtain ⟨p,fp,px⟩ := h.dyadic_restrict (h.nat_props hl).1 fx
  refine ⟨p,h.space_iff.mpr fp,?_⟩
  intro i hi v
  obtain ⟨w,_,pw,_⟩ := fp.2 _ hi
  exact ⟨fun e => h.app_unique fx (show M.App x' i w from px _ pw) e ▸ pw,fun e => px _ e⟩

variable {l' : V}

theorem cc_record_eq (f : h.TapeLusin W F) (c : h.CForecast F W L R K)
    (hl : M.E l' M.N) (r : h.CRecords F W R l' t B J)
    (xu : M.App F x' u') (yv : M.App F y' v') (uA : M.App J u' A) (vA : M.App J v' A)
    (hn : M.E n' l') (s : M.Same n' x' y')
    (score : M.App R (M.op (M.op n' t.val) x') b.val) :
    M.App R (M.op (M.op n' t.val) y') b.val := by
  have hx := (h.app_mem f.ff xu).1
  have hy := (h.app_mem f.ff yv).1
  have hn' := (h.nat_props hl).1 _ hn
  obtain ⟨a,j,eq,sc⟩ := c.grid _ hn' t x' hx
  have jt : j ≼ t := by rw [← eq];exact h.st_grow _ _
  have bj : b = j := Subtype.ext (h.app_unique c.score score sc)
  subst b
  obtain ⟨p,hp,xp⟩ := h.cc_word hl (f.sub _ hx)
  have xpn := same_cut xp ((h.nat_props hl).2 _ hn)
  have e := (r.2.2 _ _ uA _ _ _ hn hp (h.st_lts.mpr jt)).mpr ⟨x',hx,xu,xpn,sc⟩
  obtain ⟨z,hz,zv,zp,d⟩ := (r.2.2 _ _ vA _ _ _ hn hp (h.st_lts.mpr jt)).mp e
  obtain ⟨H,m,a⟩ := c.bands _ hn' t j
  have yh := m.2 _ _ _ ((a _).mpr ⟨hz,d⟩) hy
    (same_join zp (same_join (same_flip xpn) s)) zv yv
  exact ((a _).mp yh).2

end
end IU872.ZF.Ops.Model
