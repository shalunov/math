module
public import JointGroupsIntegerSystemExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem cyclicReindex_splits {I J : Type u} [DecidableEq I] [DecidableEq J] (e : I ↪ J) {n : I → ℕ} {m : J → ℕ}
    (hs : ∀ i, n i = m (e i)) :
    ∃ r : (⨁ j, IntCyclic (m j)) →+ ⨁ i, IntCyclic (n i),
      Function.LeftInverse r (cyclicReindex e hs) := by
  let r (j : J) : IntCyclic (m j) →+ ⨁ i, IntCyclic (n i) :=
    if h : j ∈ Set.range e then
      (DirectSum.of (fun k : I => IntCyclic (n k)) h.choose).comp
        (cyclicCast ((congrArg m h.choose_spec.symm).trans (hs h.choose).symm))
    else 0
  let back := DirectSum.toAddMonoid r
  have hback : back.comp (cyclicReindex e hs) = AddMonoidHom.id _ := by
    apply cyclicSum_hom_ext n
    intro i
    rw [AddMonoidHom.comp_apply,cyclicReindex_one,AddMonoidHom.id_apply]
    change DirectSum.toAddMonoid r (DirectSum.of (fun j : J => IntCyclic (m j)) (e i) (intCyclicOne (m (e i)))) = _
    rw [DirectSum.toAddMonoid_of]
    have hI : e i ∈ Set.range e := ⟨i,rfl⟩
    have hEi : hI.choose = i := e.injective hI.choose_spec
    rw [show r (e i) = (DirectSum.of (fun k : I => IntCyclic (n k)) i).comp (cyclicCast (hs i).symm) by
      unfold r
      rw [dite_eq_left hI]
      have HH : ∀ (k : I) (h : m (e i) = n k), k = i →
          (DirectSum.of (fun k : I => IntCyclic (n k)) k).comp (cyclicCast h) =
            (DirectSum.of (fun k : I => IntCyclic (n k)) i).comp (cyclicCast (hs i).symm) := by
        intro k h hk
        subst k
        rfl
      exact HH _ _ hEi]
    change DirectSum.of (fun k : I => IntCyclic (n k)) i ((cyclicCast (hs i).symm) (intCyclicOne _)) = _
    rw [cyclicCast_one]
  have hInv : Function.LeftInverse back (cyclicReindex e hs) := fun x => DFunLike.congr_fun hback x
  exact ⟨back,hInv⟩


abbrev CyclicUniformBank (b : Cardinal.{u}) :=
  ⨁ i : b.ord.ToType × ℕ, IntCyclic i.2

abbrev CommonSequenceGroup (b : Cardinal.{u}) := SequenceQuotient (CyclicUniformBank b)

theorem uniform_bank_pure_receives {A : Type u} [AddCommGroup A] {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hA : Cardinal.mk A ≤ b) :
    ∃ e : A →+ CommonSequenceGroup b, PureAddEmbedding e := by
  obtain ⟨S,⟨P⟩⟩ := abelian_has_cyclic_stages hb hA
  let E (k : ℕ) : P.I k ↪ b.ord.ToType × ℕ :=
    ⟨fun x => (toOrdinalSlots (P.small k) x,P.ord k x),
      fun _ _ h => (toOrdinalSlots (P.small k)).injective (congrArg Prod.fst h)⟩
  let s (k : ℕ) : (⨁ i, IntCyclic (P.ord k i)) →+ CyclicUniformBank b :=
    cyclicReindex (E k) (fun _ => rfl)
  have h (k : ℕ) : ∃ r : CyclicUniformBank b →+ ⨁ i, IntCyclic (P.ord k i),
      Function.LeftInverse r (s k) := cyclicReindex_splits (E k) (fun _ => rfl)
  choose r hr using h
  let e (k : ℕ) := (s k).comp (P.iso k).symm.toAddMonoidHom
  let r' (k : ℕ) := (P.iso k).toAddMonoidHom.comp (r k)
  refine ⟨S.seqEmbedding e,S.seqEmbedding_pure e r' (fun k x => ?_)⟩
  change P.iso k (r k (s k ((P.iso k).symm x))) = x
  rw [hr k,(P.iso k).apply_symm_apply]

#print axioms uniform_bank_pure_receives
end
end IU.Root.Ch17.JointGroups
