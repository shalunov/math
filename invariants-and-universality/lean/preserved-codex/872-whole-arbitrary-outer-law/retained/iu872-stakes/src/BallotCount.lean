import StakeColor

/-! Count a predicate in the model by primitive recursion on its
indicator. A graph in the structure bijects the resulting ordinal with
the selected indices, even for nonstandard ordinal lengths. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

namespace BR
open scoped Classical
variable {h : M.Model} {o : V}

def tally (r : h.BR o) : h.BR o :=
  let u := (R h o).comp (R h o)
  let f := r.comp ((L h o).pair ((L h o).comp (R h o)))
  (Z h o).prim (f.test u ((S h o).comp u))

@[simp] theorem tally_zero (r : h.BR o) (x : BN M) :
    r.tally (h.bp x h.bz) = h.bz := by simp [tally]

theorem tally_step (r : h.BR o) (x j : BN M) :
    r.tally (h.bp x (h.bs j)) = if r (h.bp x j) = h.bz then r.tally (h.bp x j)
      else h.bs (r.tally (h.bp x j)) := by
  rcases h.bcases (r (h.bp x j)) with e|⟨w,e⟩ <;> simp [tally,test,e]

end BR
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {o X Y F B f x y : V}
include h

def Lists (M : Ops V) (f X Y : V) :=
  M.Injects f X Y ∧ ∀ y, M.E y Y → ∃ x, M.App f x y

theorem list_add (u : Lists M f a.val X) (new : ¬ M.E x X)
    (plus : h.DAdd X x Y) : ∃ g, Lists M g (S a).val Y := by
  let P := fun i y => M.App f i y ∨ (i = a.val ∧ y = x)
  have tot (i) (hi : M.E i (S a).val) : ∃ y, M.E y Y ∧ P i y ∧ ∀ z, M.E z Y → P i z → z = y := by
    rcases h.succ.mp hi with old|rfl
    · obtain ⟨y,hy,iy,un⟩ := u.1.1.2 i old
      exact ⟨_,(plus _).mpr (.inl hy),.inl iy,fun _ _ e => un _
        (e.resolve_right (fun p => h.nonmem_self (p.1 ▸ old)))⟩
    · exact ⟨_,(plus _).mpr (.inr rfl),.inr ⟨rfl,rfl⟩,
        fun z _ e => (e.resolve_left (fun a => h.nonmem_self (h.app_mem u.1.1 a).1)).2⟩
  obtain ⟨g,fg,eg⟩ := h.function _ _ P (by unfold P; zf_form) tot
  refine ⟨g,⟨fg,?_⟩,?_⟩
  · intro i j y a b
    rcases ((eg _ _).mp a).2.2 with a|⟨rfl,rfl⟩ <;>
      rcases ((eg _ _).mp b).2.2 with b|⟨e,q⟩
    · exact u.1.2 _ _ _ a b
    · exact (new (q ▸ (h.app_mem u.1.1 a).2)).elim
    · exact (new (h.app_mem u.1.1 b).2).elim
    · exact e.symm
  · intro y hy
    rcases (plus _).mp hy with e|rfl
    · obtain ⟨i,iy⟩ := u.2 _ e
      exact ⟨_,(eg _ _).mpr ⟨h.succ.mpr (.inl (h.app_mem u.1.1 iy).1),hy,.inl iy⟩⟩
    · exact ⟨_,(eg _ _).mpr ⟨h.ord_next,hy,.inr ⟨rfl,rfl⟩⟩⟩

theorem tally_indices (r : h.BR o) (x n : BN M) (A : V)
    (test : ∀ j : BN M, M.E j.val A ↔ r (h.bp x j) ≠ Z) :
    ∃ B f, (∀ i, M.E i B ↔ M.E i n.val ∧ M.E i A) ∧
      Lists M f (r.tally (h.bp x n)).val B := by
  let P := fun j => ∃ k t B f, M.Enc h.pairTable x.val j k ∧
    M.App r.tally.g k t ∧ (∀ i, M.E i B ↔ M.E i j ∧ M.E i A) ∧ Lists M f t B
  have stage (j : BN M) : P j.val ↔
      ∃ B f, (∀ i, M.E i B ↔ M.E i j.val ∧ M.E i A) ∧ Lists M f (r.tally (h.bp x j)).val B := by
    constructor
    · rintro ⟨_,_,B,f,e,t,v,g⟩
      obtain rfl := h.enc_val e (h.benc x j)
      obtain rfl := h.app_unique r.tally.rt.1 t (r.tally.app _)
      exact ⟨B,f,v,g⟩
    · rintro ⟨B,f,v,g⟩
      exact ⟨_,_,B,f,h.benc x j,r.tally.app _,v,g⟩
  apply (stage n).mp
  refine h.nat_ind P (by unfold P Lists Injects IsFun Enc; zf_form) ?_ ?_ n.property
  · apply (stage Z).mpr
    rw [BR.tally_zero]
    refine ⟨M.zero,M.zero,fun i => ⟨fun e => (h.empty e).elim,And.left⟩,?_⟩
    exact ⟨⟨⟨fun _ e => (h.empty e).elim,fun _ e => (h.empty e).elim⟩,
      fun _ _ _ e => (h.empty e).elim⟩,fun _ e => (h.empty e).elim⟩
  intro i hi ih
  let j : BN M := ⟨i,hi⟩
  obtain ⟨B,f,eb,lis⟩ := (stage j).mp ih
  apply (stage (S j)).mpr
  rw [BR.tally_step]
  split
  · rename_i e
    refine ⟨B,f,?_,lis⟩
    intro u
    rw [eb]
    exact ⟨fun a => ⟨h.succ.mpr (.inl a.1),a.2⟩,fun a =>
      ⟨(h.succ.mp a.1).resolve_right (fun p => (test j).mp (p ▸ a.2) e),a.2⟩⟩
  · rename_i e
    obtain ⟨C,ec⟩ := h.sep (S j).val (fun t => M.E t A) (by zf_form)
    have plus : h.DAdd B j.val C := by
      intro u
      rw [ec,eb]
      constructor
      · rintro ⟨a,b⟩
        exact (h.succ.mp a).imp (fun q => ⟨q,b⟩) id
      · rintro (⟨a,b⟩|rfl)
        · exact ⟨h.succ.mpr (.inl a),b⟩
        · exact ⟨h.ord_next,(test j).mpr e⟩
    obtain ⟨g,u⟩ := h.list_add lis (fun b => h.nonmem_self ((eb _).mp b).1) plus
    exact ⟨C,g,ec,u⟩

end
end IU872.ZF.Ops.Model

