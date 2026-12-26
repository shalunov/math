import CondField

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

variable {N W' K' R' l' : V}

def CBits (L : V) :=
  ∀ i x, M.E i M.N → M.E x h.tape → (M.App L i x ↔ M.App x i (M.succ M.zero))

theorem cc_bits : ∃ L, h.CBits L := by
  obtain ⟨L,_,e⟩ := h.graph M.N h.tape (fun i x => M.App x i (M.succ M.zero)) (by zf_form)
  exact ⟨L,fun i x hi hx => (e _ _).trans ⟨fun v => v.2.2,fun z => ⟨hi,hx,z⟩⟩⟩

def CQuant (r t b u v d : BN M) :=
  r ⊠ t ⊠ u ≼ r ⊠ b ⊠ (u ⊞ v) ⊞ d ∧
    r ⊠ b ⊠ (u ⊞ v) ≼ r ⊠ S t ⊠ u ⊞ (r ⊠ v ⊞ d)

theorem cc_quant (eq : b ⊞ a = t)
    (hi : ∀ i : BN M, a = S i → h.CBound r (S i) u b v d)
    (lo : ∀ j : BN M, b = S j → h.CBound r j v (S a) u d) :
    h.CQuant r t b u v d := by
  have pos (k : BN M) : k = Z ∨ ∃ i, k = S i := by
    rcases h.st_lt_or Z k with e|e
    · obtain ⟨i,w⟩ := h.st_diff (h.st_sle.mpr e)
      rw [h.st_sadd,h.st_zadd] at w
      exact .inr ⟨i,w.symm⟩
    exact .inl (h.st_antisymm e (h.st_zle _))
  subst t
  constructor
  · rw [h.vm_dis,h.vm_sum,h.vm_dis _ u v,h.st_assoc]
    apply (h.st_left _).mpr
    rcases pos a with e|⟨i,e⟩
    · rw [e,h.vm_z,h.vm_zz]; exact h.st_zle _
    rw [e]
    exact hi i e
  rw [← h.st_succ,h.vm_dis _ b (S a),h.vm_sum,h.vm_dis _ u v,h.st_assoc]
  apply (h.st_left _).mpr
  rcases pos b with e|⟨j,e⟩
  · rw [e,h.vm_z,h.vm_zz]; exact h.st_zle _
  rw [e,h.vm_s r j,h.vm_sum,h.st_comm (r ⊠ v) d,← h.st_assoc]
  exact (h.st_mono _).mpr (lo j e)

theorem cc_numeric (eq : b ⊞ a = t) (br : h.CBracket D C a b) (p : CPieces M D C A B)
    (cap : h.PrefixCap (h.cprice r Z t).val h.tape O)
    (cd : VC M (h.space n.val M.two) d.val) (rx : h.CRead O A n X) (cx : VC M X u.val)
    (ry : h.CRead O B n Y) (cy : VC M Y v.val) : h.CQuant r t b u v d := by
  have hq (i j : BN M) (w : i ⊞ j = t) : h.cprice r i j = h.cprice r Z t := by
    unfold cprice
    rw [w,h.st_zadd]
  apply h.cc_quant eq
  · intro i ai
    apply (br A B p).1 i ai r n d O X Y u v _ cd rx cx ry cy
    rwa [hq _ _ (by rw [← ai,h.st_comm];exact eq)]
  intro j bj
  apply (br A B p).2 j bj r n d O Y X v u _ cd ry cy rx cx
  rwa [hq _ _ (by rw [h.st_succ,← h.st_sadd,← bj];exact eq)]


def CStems (M : Ops V) (j z U X Y : V) :=
  (∀ p, M.E p X ↔ M.E p U ∧ M.Same j z p ∧ M.App p j (M.succ M.zero)) ∧
  (∀ p, M.E p Y ↔ M.E p U ∧ M.Same j z p ∧ ¬ M.App p j (M.succ M.zero))

theorem cc_stems (j z U : V) : ∃ X Y, CStems M j z U X Y := by
  obtain ⟨X,x⟩ := h.sep U (fun p => M.Same j z p ∧ M.App p j (M.succ M.zero))
    (by unfold Same;zf_form)
  obtain ⟨Y,y⟩ := h.sep U (fun p => M.Same j z p ∧ ¬ M.App p j (M.succ M.zero))
    (by unfold Same;zf_form)
  exact ⟨X,Y,x,y⟩

theorem cc_stem_read (f : h.CField I P O n H) (u : M.App H i' U)
    (t' : ∀ x, M.App P i' x → M.E x W)
    (bits : h.CBits L) (jn : M.E j' n.val) (d : CEvent M W L j' D)
    (e : ∀ x, M.E x C ↔ M.App P i' x ∧ M.Same j' z' x)
    (p : CPieces M D C A B) (s : CStems M j' z' U X Y) : h.CRead O A n X ∧ h.CRead O B n Y := by
  have su := h.pow.mp (h.app_mem f.func u).2
  have aux (q x) (fq : M.IsFun q n.val M.two) (hx : M.E x h.tape) (qx : M.Sub q x)
      (no : ¬ M.E x O) : (M.E q X ↔ M.E x A) ∧ (M.E q Y ↔ M.E x B) := by
    have same : M.Same n.val q x := by
      intro i hi v
      obtain ⟨b,_,qb,_⟩ := fq.2 _ hi
      exact ⟨fun v => qx _ v,fun xv => h.app_unique (h.space_iff.mp hx)
        (show M.App x i b from qx _ qb) xv ▸ qb⟩
    have sm := same_cut same ((h.nat_props n.property).2 _ jn)
    have iff : M.Same j' z' q ↔ M.Same j' z' x :=
      ⟨fun v => same_join v sm,fun v => same_join v (same_flip sm)⟩
    rw [s.1,s.2,p.1,p.2,e,d,f.readback _ _ _ _ u fq hx qx no,iff,same _ jn,
      bits _ _ ((h.nat_props n.property).1 _ jn) hx]
    exact ⟨⟨fun z => ⟨⟨z.1,z.2.1⟩,t' _ z.1,z.2.2⟩,fun z => ⟨z.1.1,z.1.2,z.2.2⟩⟩,
      ⟨fun z => ⟨⟨z.1,z.2.1⟩,fun w => z.2.2 w.2⟩,
        fun z => ⟨z.1.1,z.1.2,fun w => z.2 ⟨t' _ z.1.1,w⟩⟩⟩⟩
  exact ⟨⟨(fun _ v => su _ ((s.1 _).mp v).1),fun _ _ a b c d => (aux _ _ a b c d).1⟩,
    (fun _ v => su _ ((s.2 _).mp v).1),fun _ _ a b c d => (aux _ _ a b c d).2⟩

def CFit (R I H O : V) (m l : V) (r t d : BN M) :=
  ∀ i U, M.E i I → M.App H i U → ∀ j z X Y, M.E j l → M.Sub m j → CStems M j z U X Y →
    ∀ u v : BN M, VC M X u.val → VC M Y v.val →
    ∀ x, M.E x h.tape → ¬ M.E x O → M.Same j z x → ∀ b : BN M,
      M.App R (M.op (M.op j t.val) x) b.val →
        ((∃ p, M.E p U ∧ M.Sub p x) → h.CQuant r t b u v d)


theorem cc_fit (bits : h.CBits L) (panel : h.CPanel F W L R C I J m' l' t P)
    (f : h.CField I P O n H) (ln : M.Sub l' n.val)
    (cap : h.PrefixCap (h.cprice r Z t).val h.tape O)
    (cd : VC M (h.space n.val M.two) d.val)
    (funR : M.IsFun R (h.prod (h.prod M.N M.N) W) M.N) :
    h.CFit R I H O m' l' r t d := by
  intro i U _ u j z X Y jl mj s a b ca cb x hx no zx w app ex
  obtain ⟨p,pu,px⟩ := ex
  have fp := h.space_iff.mp (h.pow.mp (h.app_mem f.func u).2 _ pu)
  have ip := (f.readback _ _ _ _ u fp hx px no).mp pu
  obtain ⟨D,d'⟩ := h.cc_event W L j
  obtain ⟨A,e,ma,q⟩ := panel.cells i j z D jl mj d'
  have xa := (e _).mpr ⟨ip,zx⟩
  obtain ⟨l,v,eq,r',br⟩ := q ⟨x,xa⟩
  obtain rfl : w = v := Subtype.ext (h.app_unique funR app (r' _ xa))
  obtain ⟨U',W',p'⟩ := h.cc_pieces D A
  obtain ⟨rx,ry⟩ := h.cc_stem_read f u (fun _ y => (panel.typed _ _ y).2)
    bits (ln _ jl) d' e p' s
  exact h.cc_numeric eq (br _ (fun _ v => v) ma) p' cap cd rx ca ry cb

end
end IU872.ZF.Ops.Model
