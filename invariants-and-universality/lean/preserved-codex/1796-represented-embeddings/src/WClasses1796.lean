import WCode1796

/-! External classes of Boolean-valued groups. A small presentation enumerates
the whole carrier locally. A countable base is required for the metric cases.
These definitions do not quantify over ZFC models. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal EastonBV EastonBV.Name IU1631 IU1632 Ascent
open InvariantsUniversality.ModelHistory
universe u

def Based (M : WTests.{u}) : Prop :=
  Nonempty (Enumeration M) ∧
  (∀ i x, mem x (M.U i) ≤ mem x M.carrier) ∧
  (∀ i j, ∃ k, ∀ x, mem x (M.U k) ≤ mem x (M.U i) ⊓ mem x (M.U j)) ∧
  (∀ i g, ∃ j, ∀ x, mem g M.carrier ⊓ mem x (M.U j) ≤
    mem (M.prod (M.prod g x) (M.inv g)) (M.U i)) ∧
  ∀ x, mem x M.carrier ⊓ (⨅ i, mem x (M.U i)) ≤ beq x M.unit

def CountableBased (M : WTests.{u}) : Prop :=
  Based M ∧ ∃ s : ℕ → Label.{u}, ∀ i, ∃ n, ∀ x, mem x (M.U (s n)) ≤ mem x (M.U i)

def Commuting (M : WTests.{u}) : Prop :=
  ∀ x y, mem x M.carrier ⊓ mem y M.carrier ≤ beq (M.prod x y) (M.prod y x)

def Laws (T : Set GroupIdentity) (M : WTests.{u}) : Prop :=
  SatisfiesGroupIdentities M.Section T

namespace ZeroQuot
variable (V : Field.{u})

theorem enumerated : Nonempty (Enumeration (tests V)) := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp free_le.{u}
  refine ⟨fun a => cls V (Function.invFun e a),fun _ => member _ _,fun x => ?_⟩
  apply pieces (V := V) (x := x) le_rfl
  intro a
  refine le_iSup_of_le (e a) ?_
  rw [Function.leftInverse_invFun e.injective a]
  exact inf_le_right

theorem ball_mono {i j : Label.{u}} (h : (eps (levels i)).val ≤ (eps (levels j)).val)
    (x : W.{u}) : mem x (ball V i) ≤ mem x (ball V j) := by
  rw [ball,ball,coef,coef]
  exact iSup_mono fun _ => inf_le_inf_right _ (truth_mono fun _ g => g.trans_le h)

theorem base : CountableBased (tests V) := by
  refine ⟨⟨enumerated V,?_,?_,?_,?_⟩,seq,?_⟩
  · intro i x
    change mem x (ball V i) ≤ mem x (carrier V)
    rw [ball,coef]
    exact iSup_le fun _ => inside inf_le_right
  · intro i j
    rcases le_total (eps (levels i)).val (eps (levels j)).val with h|h
    · exact ⟨i,fun x => le_inf le_rfl (ball_mono V h x)⟩
    · exact ⟨j,fun x => le_inf (ball_mono V h x) le_rfl⟩
  · intro i g
    refine ⟨i,fun x => ?_⟩
    apply pieces (V := V) (x := g) inf_le_left
    intro a
    change (mem g (carrier V) ⊓ mem x (ball V i)) ⊓ beq g (cls V a) ≤ _
    rw [ball,coef,inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun c => ?_
    have step {p : C.{u}} (ha : p ≤ beq g (cls V a)) (hc : p ≤ beq x (cls V c))
        (hd : p ≤ near V i c) : p ≤ mem (times V (times V g x) (neg V g)) (ball V i) := by
      apply in_ball i (mul_eq (mul_eq ha hc) (neg_eq ha))
      rwa [mul_comm a,mul_inv_cancel_right]
    exact step inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_left.trans (inf_le_right.trans inf_le_left))
  · intro x
    exact (inf_le_inf_left _ (le_iInf fun n => iInf_le _ (seq n))).trans (separates V x)
  · intro i
    refine ⟨levels i,fun x => ball_mono V ?_ x⟩
    rw [seq,(levels_onto (levels i)).choose_spec]

end ZeroQuot

theorem table_bound (h : GCH.{u}) : #Table.{u} ≤ 2 ^ K.{u} := by
  have hk := fixedK_uncountable.{u}.le
  have hl : #Label.{u} = K := mk_ord_toType _
  simp only [Table,mk_arrow,mk_prod,lift_id,hl,(fixed_cohen h).size,Cardinal.mul_eq_self hk]
  exact ((power_le_power_right (cantor fixedK).le).trans_eq power_mul.symm).trans
    (power_le_power_left (by norm_num) (Cardinal.mul_eq_self hk).le)

theorem table_upper (h : GCH.{u}) (P : WTests.{u} → Prop)
    (hs : ∀ M, P M → Nonempty (Enumeration M)) : Upper P Embeds (2 ^ K) := by
  let S := {a : Table.{u} | ∃ M, P M ∧ ∃ f : Enumeration M, code f = a}
  choose H good fs using fun a : S => a.property
  refine ⟨S,H,(mk_subtype_le _).trans (table_bound h),good,fun M hm => ?_⟩
  obtain ⟨f⟩ := hs M hm
  let i : S := ⟨code f,M,hm,f,rfl⟩
  obtain ⟨g,hg⟩ := fs i
  exact ⟨i,transfer hg.symm⟩

end FixedCardinal.SectionHost
