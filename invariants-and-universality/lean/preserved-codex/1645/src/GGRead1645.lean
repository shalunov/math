import GGLaws1645

/-! Read the whole truth value of every bit and separate both
families of labels, including across the two axes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}} {L : Law}

def GroupWitness (L : Law) (A : GTKey a → B) : Prop :=
  ∃ (G : GroupName B a) (R S : Color a → Val B a),
    (∀ p, L.holds p G) ∧
    (∀ i, G.has ⊤ (R i)) ∧ (∀ i, G.has ⊤ (S i)) ∧
    (∀ i j, i ≠ j → (R i).agree (R j) = ⊥) ∧
    (∀ i j, i ≠ j → (S i).agree (S j) = ⊥) ∧
    (∀ i j, (R i).agree (S j) = ⊥) ∧
    ∀ x, (G.mul (R (x ⟨0⟩)) (S (x ⟨1⟩))).agree
      (G.mul (S (x ⟨1⟩)) (R (x ⟨0⟩))) = A x

namespace GG.Model
variable (g : Model B a L)

theorem separate (u v : g.T.X) (hne : u ≠ v) :
    (g.pure u).agree (g.pure v) = ⊥ :=
  bot_unique (check fun U he =>
    (hne (((g.pure_at U u).iff (g.pure_at U v)).mp he)).elim)

theorem entry (x : GTKey a) :
    (g.group.mul (g.pure (g.T.R (x ⟨0⟩))) (g.pure (g.T.S (x ⟨1⟩)))).agree
      (g.group.mul (g.pure (g.T.S (x ⟨1⟩))) (g.pure (g.T.R (x ⟨0⟩)))) = g.A x := by
  let u := g.T.R (x ⟨0⟩)
  let v := g.T.S (x ⟨1⟩)
  have h (U : Ultra B) :
      U.holds ((g.group.mul (g.pure u) (g.pure v)).agree
        (g.group.mul (g.pure v) (g.pure u))) ↔ U.holds (g.A x) := by
    have hu := g.pure_at U u
    have hv := g.pure_at U v
    exact ((hu.mul hv).iff (hv.mul hu)).trans
      ((g.T.test (g.σ U) x).trans (bits_eq g.A U x))
  exact le_antisymm (check fun U => (h U).mp) (check fun U => (h U).mpr)

theorem witness : GroupWitness L g.A :=
  ⟨g.group,g.pure ∘ g.T.R,g.pure ∘ g.T.S,g.holds,fun _ => g.pure_mem _ _,
    fun _ => g.pure_mem _ _,fun _ _ h => g.separate _ _ (g.T.rinj.ne h),
    fun _ _ h => g.separate _ _ (g.T.sinj.ne h),fun i j => g.separate _ _ (g.T.apart i j),
    g.entry⟩

end GG.Model

theorem liftGroupTest (t : GroundTest a L) (A : GTKey a → B) : GroupWitness L A := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (t.size.trans_eq (mk_ord_toType a).symm)
  exact (GG.Model.mk t A e).witness

theorem groupTests_of_witness (h : ∀ A : GTKey a → B, GroupWitness L A) :
    GroupTests B a L := by
  intro q hq A
  obtain ⟨G,R,S,hG,hr,hs,_,_,_,he⟩ := h A
  exact ⟨q,le_rfl,hq,G,hG q,R,S,fun i => le_top.trans (hr i),fun i => le_top.trans (hs i),
    fun x => congrArg (q ⊓ ·) (he x)⟩

end IU1645
end
#print axioms IU1645.GG.Model.entry
#print axioms IU1645.liftGroupTest
#print axioms IU1645.groupTests_of_witness
