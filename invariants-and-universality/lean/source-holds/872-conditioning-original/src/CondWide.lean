import CondSmall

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

def ctests (I : V) (l : BN M) := h.prod I (h.prod l.val (h.space l.val M.two))

theorem cc_tests (fi : h.DFin I) (l : BN M) : h.DFin (h.ctests I l) :=
  h.df_prod fi (h.df_prod (h.df_nat l.property) (h.df_space (h.df_nat l.property)))

def CSlice (M : Ops V) (j x U A : V) := ∀ p, M.E p A ↔ M.E p U ∧ M.Same j x p

theorem cc_slice_map (f : h.CField I P O n B) (l : BN M) :
    ∃ G, M.IsFun G (h.ctests I l) (M.pow (h.space n.val M.two)) ∧
      ∀ i j z U A, M.App B i U → M.App G (M.op i (M.op j z)) A → CSlice M j z U A := by
  let R := fun w A => ∃ i j z U, w = M.op i (M.op j z) ∧ M.App B i U ∧ CSlice M j z U A
  obtain ⟨G,g,e⟩ := h.function (h.ctests I l) (M.pow (h.space n.val M.two)) R
    (by unfold R CSlice Same;zf_form) (by
      intro w hw
      obtain ⟨i,v,hi,hv,rfl⟩ := h.prod_iff.mp hw
      obtain ⟨j,z,_,_,rfl⟩ := h.prod_iff.mp hv
      obtain ⟨U,su,a,_⟩ := f.func.2 _ hi
      obtain ⟨A,p⟩ := h.sep U (fun q => M.Same j z q) (by unfold Same;zf_form)
      refine ⟨A,h.pow.mpr (fun _ y => h.pow.mp su _ ((p _).mp y).1),⟨i,j,z,U,rfl,a,p⟩,?_⟩
      rintro C _ ⟨_,_,_,_,eq,c,y⟩
      obtain ⟨rfl,s⟩ := h.op_inj.mp eq
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp s
      obtain rfl := h.app_unique f.func a c
      exact h.ext fun _ => (y _).trans (p _).symm)
  refine ⟨G,g,?_⟩
  intro i j z U A u w
  obtain ⟨_,_,_,_,_,_,eq,b,s⟩ := (e _ _).mp w
  obtain ⟨rfl,p⟩ := h.op_inj.mp eq
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp p
  obtain rfl := h.app_unique f.func u b
  exact s

def CWide (l x U : V) (d r : BN M) :=
  ∀ j A, M.E j l → CSlice M j x U A → ∀ a : BN M, VC M A a.val → d ≼ a ⊠ r

theorem cc_wide (f : h.CField I P O n B) (fi : h.DFin I) (ln : l ≼ n)
    (ci : VC M (h.ctests I l) i.val) (cd : VC M (h.space n.val M.two) d.val)
    (ct : VC M (h.space k.val M.two) t.val) (ri : t ⊠ S i ≼ r) :
    ∃ Q, h.PrefixCap k.val h.tape Q ∧ ∀ x p i U, M.E x h.tape → ¬ M.E x Q →
      M.Sub p x → M.App B i U → M.E p U → h.CWide l.val x U d r := by
  obtain ⟨G,g,e⟩ := h.cc_slice_map f l
  obtain ⟨Q,cq,w⟩ := h.cc_thin (h.cc_tests fi l) ci cd ct g ri
  refine ⟨Q,cq,?_⟩
  intro x p i U hx nq px u pu j A jl s a ca
  obtain ⟨z,hz,xz⟩ := h.cc_word l.property hx
  obtain ⟨hi,su⟩ := h.app_mem f.func u
  obtain ⟨Y,_,v,_⟩ := g.2 _ (h.op_mem.mpr ⟨hi,h.op_mem.mpr ⟨jl,hz⟩⟩)
  have z : M.Same j x z := same_cut xz ((h.nat_props l.property).2 _ jl)
  have ay : A = Y := by
    apply h.ext
    intro b
    rw [s,e i _ _ _ Y u v]
    exact and_congr Iff.rfl ⟨fun t => same_join (same_flip z) t,fun t => same_join z t⟩
  subst Y
  refine w _ _ _ _ hx nq px v ((s _).mpr ⟨pu,?_⟩) a ca
  have fp := h.space_iff.mp (h.pow.mp su _ pu)
  intro k' hk b
  obtain ⟨v,_,pv,_⟩ := fp.2 _ (ln _ ((h.nat_props l.property).2 _ jl _ hk))
  exact ⟨fun y => h.app_unique (h.space_iff.mp hx)
    (show M.App x k' v from px _ pv) y ▸ pv,fun y => px _ y⟩


def CClose (t b s p : BN M) :=
  t ⊠ p ≼ b ⊠ s ⊞ s ∧ b ⊠ s ≼ t ⊠ p ⊞ (s ⊞ s)

theorem cc_tight (z : Z ≺ r) (wide : d ≼ (u ⊞ v) ⊠ r)
    (fit : h.CQuant r t b u v d) :
    t ⊠ u ≼ b ⊠ (u ⊞ v) ⊞ (u ⊞ v) ∧ b ⊠ (u ⊞ v) ≼ t ⊠ u ⊞ (u ⊞ v ⊞ (u ⊞ v)) := by
  have x (a c : BN M) : r ⊠ a ⊠ c = a ⊠ c ⊠ r := by ac_rfl
  obtain ⟨l,h'⟩ := fit
  rw [x,x] at l
  rw [x,x,h.vm_ss,h.vm_comm r] at h'
  constructor
  · apply h.vm_cancel z
    rw [h.vm_sum]
    exact st_trans l ((h.st_left _).mpr wide)
  apply h.vm_cancel z
  rw [h.vm_sum (t ⊠ u) (u ⊞ v ⊞ (u ⊞ v)),h.vm_sum (u ⊞ v) (u ⊞ v),
    h.vm_sum u v,h.st_assoc,← h.st_assoc (t ⊠ u ⊠ r),← h.vm_sum]
  exact st_trans h' ((h.st_left _).mpr ((h.st_left _).mpr (st_trans wide
    (by rw [h.vm_sum]; exact fun _ v => v))))

theorem cc_close (z : Z ≺ r) (pos : Z ≺ (u ⊞ v))
    (wide : d ≼ (u ⊞ v) ⊠ r) (fit : h.CQuant r t b u v d)
    (eq : (u ⊞ v) ⊠ p = u ⊠ s) : h.CClose t b s p := by
  obtain ⟨l,g⟩ := h.cc_tight z wide fit
  have e : t ⊠ p ⊠ (u ⊞ v) = t ⊠ u ⊠ s := by
    rw [h.vm_assoc,h.vm_comm p,eq,h.vm_assoc]
  have f : b ⊠ s ⊠ (u ⊞ v) = b ⊠ (u ⊞ v) ⊠ s := by ac_rfl
  constructor
  · apply h.vm_cancel pos
    rw [e,h.vm_sum,f,h.vm_comm s,← h.vm_sum]
    exact h.vm_mono s l
  apply h.vm_cancel pos
  rw [f,h.vm_sum,e,h.vm_sum,h.vm_comm s (u ⊞ v),← h.vm_sum,← h.vm_sum]
  exact h.vm_mono s g

end
end IU872.ZF.Ops.Model
