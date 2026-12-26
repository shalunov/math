import CondWide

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

variable {Z₁ Z₂ W' l' p' : V}

theorem cc_subsame (fp : M.IsFun p' n.val M.two) (hx : M.E x' h.tape) (px : M.Sub p' x') :
    M.Same n.val x' p' := by
  intro i hi v
  obtain ⟨b,_,pb,_⟩ := fp.2 _ hi
  exact ⟨fun e => h.app_unique (h.space_iff.mp hx) (show M.App x' i b from px _ pb) e ▸ pb,
    fun e => px _ e⟩

theorem cc_branch (sa : M.Sub U (h.space n.val M.two))
    (clock : ∀ p, M.E p (h.space n.val M.two) → (M.App H i' p ↔ M.App p j' (M.succ M.zero)))
    (slice : CSlice M j' x' U A) (br : VBranch M H i' A B C) :
    CStems M j' x' U B C := by
  have e (z) (hz : M.E z U) := clock z (sa _ hz)
  constructor
  · intro z
    rw [br.1,slice]
    exact ⟨fun v => ⟨v.1.1,v.1.2,(e _ v.1.1).mp v.2⟩,
      fun v => ⟨⟨v.1,v.2.1⟩,(e _ v.1).mpr v.2.2⟩⟩
  intro z
  rw [br.2,slice]
  exact ⟨fun v => ⟨v.1.1,v.1.2,fun t => v.2 ((e _ v.1.1).mpr t)⟩,
    fun v => ⟨⟨v.1,v.2.1⟩,fun t => v.2.2 ((e _ v.1).mp t)⟩⟩

theorem cc_bit_ext {x y : V} (hx : M.E x h.tape) (fy : M.IsFun y n.val M.two)
    (jn : M.E j' n.val) (e : M.App x j' (M.succ M.zero) ↔ M.App y j' (M.succ M.zero)) :
    ∀ v, M.App x j' v ↔ M.App y j' v := by
  have fx := h.space_iff.mp hx
  obtain ⟨a,ha,xa,_⟩ := fx.2 _ ((h.nat_props n.property).1 _ jn)
  obtain ⟨b,hb,yb,_⟩ := fy.2 _ jn
  have eq : a = b := by
    rcases h.succ.mp ha with az|ao
    · rcases h.succ.mp hb with bz|bo
      · rcases h.succ.mp az with no|rfl
        · exact (h.empty no).elim
        rcases h.succ.mp bz with no|rfl
        · exact (h.empty no).elim
        rfl
      subst b
      exact h.app_unique fx xa (e.mpr yb)
    subst a
    exact h.app_unique fy (e.mp xa) yb
  subst b
  exact fun _ => ⟨fun v => h.app_unique fx xa v ▸ yb,fun v => h.app_unique fy yb v ▸ xa⟩

theorem cc_slice_next (hx : M.E x' h.tape) (jn : M.E j' n.val)
    (su : M.Sub U (h.space n.val M.two))
    (c : CStems M j' x' U B C) :
    (M.App x' j' (M.succ M.zero) → CSlice M (M.succ j') x' U B) ∧
    (¬ M.App x' j' (M.succ M.zero) → CSlice M (M.succ j') x' U C) := by
  have ext (p) (pu : M.E p U) (s : M.Same j' x' p)
      (e : M.App x' j' (M.succ M.zero) ↔ M.App p j' (M.succ M.zero)) :
      M.Same (M.succ j') x' p := by
    intro i hi
    rcases h.succ.mp hi with a|rfl
    · exact s i a
    exact h.cc_bit_ext hx (h.space_iff.mp (su _ pu)) jn e
  have cut : M.Sub j' (M.succ j') := fun _ a => h.succ.mpr (.inl a)
  constructor
  · intro bit p
    rw [c.1]
    exact ⟨fun v => ⟨v.1,ext _ v.1 v.2.1 ⟨fun _ => v.2.2,fun _ => bit⟩⟩,
      fun v => ⟨v.1,same_cut v.2 cut,(v.2 _ h.ord_next _).mp bit⟩⟩
  intro bit p
  rw [c.2]
  exact ⟨fun v => ⟨v.1,ext _ v.1 v.2.1 ⟨fun e => (bit e).elim,fun e => (v.2.2 e).elim⟩⟩,
    fun v => ⟨v.1,same_cut v.2 cut,fun e => bit ((v.2 _ h.ord_next _).mpr e)⟩⟩


theorem cc_quote (z : Z ≺ r) (fld : h.CField I P O n J) (app : M.App J i' U)
    (fit : h.CFit R I J O m.val l.val r t d) (wide : h.CWide l.val x' U d r)
    (hx : M.E x' h.tape) (no : ¬ M.E x' O) (pu : M.E p' U) (px : M.Sub p' x')
    (ln : l ≼ n) (mj : m ≼ j) (jl : j ≺ l)
    (clock : ∀ p, M.E p (h.space n.val M.two) → (M.App H k.val p ↔ M.App p j.val (M.succ M.zero)))
    (sl : CSlice M j.val x' U A) (br : VBranch M H k.val A B C)
    (quotes : VQuotes M (h.space n.val M.two) T s.val L) (av : M.App L (M.op A B) a.val)
    (score : M.App R (M.op (M.op j.val t.val) x') b.val) :
    h.CClose t b s a ∧ (M.App H k.val p' → CSlice M (S j).val x' U B) ∧
      (¬ M.App H k.val p' → CSlice M (S j).val x' U C) := by
  obtain ⟨hi,hU⟩ := h.app_mem fld.func app
  have su := h.pow.mp hU
  have sa : M.Sub A (h.space n.val M.two) := fun _ v => su _ ((sl _).mp v).1
  have sb : M.Sub B (h.space n.val M.two) := fun _ v => sa _ ((br.1 _).mp v).1
  have stems := h.cc_branch su clock sl br
  have jn : M.E j.val n.val := ln _ jl
  have nxt := h.cc_slice_next hx jn su stems
  have same := h.cc_subsame (n:=n) (h.space_iff.mp (su _ pu)) hx px
  have bit := (clock _ (su _ pu)).trans (same _ jn _).symm
  refine ⟨?_,fun v => nxt.1 (bit.mp v),fun v => nxt.2 (fun w => v (bit.mpr w))⟩
  obtain ⟨_,y,u,cy,cu,rate⟩ := (quotes _ _ _ sa sb a.property).mp av
  have fc := h.df_sub (B:=C) (h.df_space (h.df_nat n.property)) (fun _ v => sa _ ((br.2 _).mp v).1)
  obtain ⟨v,cv⟩ := h.vc_count fc
  let w : BN M := ⟨u,cu.1⟩
  have ca := h.vc_union (h.df_sub (h.df_space (h.df_nat n.property)) sb) (vb_part br) (a:=w) cu cv
  have yw := h.vc_eq (a:=⟨y,cy.1⟩) cy ca
  rw [show y = (w ⊞ v).val from congrArg Subtype.val yw] at rate
  have mem : M.E p' A := (sl _).mpr ⟨pu,same_cut same ((h.nat_props n.property).2 _ jn)⟩
  have quant := fit _ _ hi app _ x' _ _ jl mj stems w v cu cv x' hx no
    (fun _ _ _ => Iff.rfl) b score ⟨p',pu,px⟩
  exact h.cc_close z (h.cc_positive ca mem) (wide _ _ jl sl _ ca) quant
    ((h.vf_iff (x:=w)).mp rate).2

end
end IU872.ZF.Ops.Model
