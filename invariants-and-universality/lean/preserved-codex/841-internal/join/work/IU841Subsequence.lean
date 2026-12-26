import IU841Independent
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

variable {P f g m r L : M}
open IU842 (allY)


theorem subInvariant (h : d.Inputs K) (space : spec P (fun x => sub x d.w))
    (lm : IU842.law d.z d.w (allY P) m) (fm' : FairMass h P m)
    (fr : fn (el P) (el P) r) (F : NatI h.zf → NatI h.zf)
    (inj : Function.Injective F) (pr : projects h.zf r F) :
    transported r m m (allY P) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨n,ln,tr⟩ := push h.zf lm fr
  suffices n = m by exact this ▸ tr
  apply fairUnique h space ln lm _ fm'
  let prop (i : NatI h.zf) := ∀ x a, IU842.cyl P i.val x a →
    IU842.mass z n a = grid h i 1
  let R (i : M) := ∀ x a u, IU842.cyl P i x a → IU842.G n a u → gridCode d i d.o u
  have eq (i : NatI h.zf) : prop i ↔ R i.val := by
    have gc (u : M) : gridCode d i.val d.o u ↔ u = (grid h i 1).val := by
      rw [← oneVal h.zf]; exact gridCodeIff h _ _ _
    constructor
    · intro e x a u ca au
      exact (gc _).mpr ((z.valMass ln au).symm.trans (congrArg Mass.val (e x a ca)))
    · intro e x a ca
      have ax : sub a P := fun _ t => ((ca _).mp t).1
      exact Mass.ext ((gc _).mp (e _ _ _ ca (z.atMass ln ax)))
  refine internalInd h.zf prop R (by fm) eq ?_ ?_
  · intro x a ca
    have ea := z.cylUnique ca (z.cylEmpty P x)
    subst a
    exact (pushMass h.zf lm ln tr (subRefl P) (invWhole fr)).symm.trans
      (fm' 0 _ _ (z.cylEmpty P x))
  · intro i ih x A ca
    obtain ⟨S,cs⟩ := z.cylExists P i.val x
    obtain ⟨B,cb⟩ := z.sep P (fun w => IU842.agrees i.val x w ∧
      ¬ (IU842.e i.val x ↔ IU842.e i.val w)) (by fm)
    have sa : sub A P := fun _ t => ((ca _).mp t).1
    have sb : sub B P := fun _ t => ((cb _).mp t).1
    have ss : sub S P := fun _ t => ((cs _).mp t).1
    have e := branchEqual h space lm fm' fr F inj pr ln tr i x A B ca cb
    have sum := z.massSplit ln sa sb ss (by
      intro t ta tb
      exact ((cb _).mp tb).2.2 (((ca _).mp ta).2 _ (NN.nextGt i))) (by
      intro t
      rw [cs,ca,cb]
      constructor
      · rintro ⟨tp,xt⟩
        by_cases c : IU842.e i.val x ↔ IU842.e i.val t
        · refine .inl ⟨tp,?_⟩
          intro k ki
          exact ((i.step _).mp ki).elim (xt k) (fun e => e.symm ▸ c)
        · exact .inr ⟨tp,xt,c⟩
      · rintro (⟨tp,xt⟩|⟨tp,xt,_⟩)
        · exact ⟨tp,xt.restrict (fun _ v => (i.step _).mpr (.inl v))⟩
        · exact ⟨tp,xt⟩)
    rw [← e,ih x S cs,← gridStep h i,gridAdd] at sum
    exact le_antisymm (le_of_not_gt fun lt => (add_lt_add lt lt).ne sum.symm)
      (le_of_not_gt fun lt => (add_lt_add lt lt).ne sum)
end
end IU841.Link
