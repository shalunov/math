module
public import SKColdCurrentSingleSector
public import SKColdCurrentColorCount

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators ENNReal Classical
namespace SKCold.Current

variable {E V : Type} [Fintype E]

abbrev UpCount (cap : E → ℕ) := ∀ e, Fin (cap e+1)

def upCount (cap : E → ℕ) (c : Copies cap → Parity) : UpCount cap :=
  fun e => ⟨orbitCurrent cap c e, by have h := orbitCurrent_total cap c e; omega⟩

def splitSources (src dst : E → V) (cap : E → ℕ) (A B : V → Parity) (u : UpCount cap) : Prop :=
  parity src dst (fun e => ((u e : ℕ) : Parity))=A ∧
    parity src dst (fun e => ((cap e-(u e : ℕ):ℕ) : Parity))=B

def ColorFiber (src dst : E → V) (cap : E → ℕ) (A B : V → Parity) (u : UpCount cap) :=
  {c : Copies cap → Parity // (∀ e, orbitCurrent cap c e=(u e:ℕ)) ∧
    splitSources src dst cap A B u}

omit [Fintype E] in
theorem complement_current {cap : E → ℕ} {c : Copies cap → Parity} (u : UpCount cap)
    (hu : ∀ e, orbitCurrent cap c e=(u e:ℕ)) (e : E) :
    orbitCurrent cap (complement c) e=cap e-(u e:ℕ) := by
  have h := orbitCurrent_total cap c e
  rw [hu] at h
  omega

def jointFiberEquiv (src dst : E → V) (cap : E → ℕ) (A B : V → Parity) :
    sameGraphSectors src dst cap A B ≃ Σ u : UpCount cap, ColorFiber src dst cap A B u := by
  refine {
    toFun := fun c => ⟨upCount cap c.val, ⟨c.val, (fun _ => rfl), ?_⟩⟩
    invFun := fun p => ⟨p.2.val, ?_⟩
    left_inv := fun c => Subtype.ext rfl
    right_inv := ?_ }
  · have cu := c.property.1
    have cd := c.property.2
    change parity (src ∘ Sigma.fst : Copies cap → V) (dst ∘ Sigma.fst) (complement c.val)=B at cd
    refine ⟨(parity_orbitCurrent src dst cap c.val).trans cu,?_⟩
    have he : (fun e => ((cap e-(upCount cap c.val e:ℕ):ℕ) : Parity)) =
        fun e => (orbitCurrent cap (complement c.val) e : Parity) :=
      funext fun e => congrArg (fun n : ℕ => (n:Parity)) (complement_current _ (fun _ => rfl) e).symm
    rw [he,parity_orbitCurrent]; exact cd
  · obtain ⟨hUp, hS⟩ := p.2.property
    have hQ : (fun e => (orbitCurrent cap p.2.val e : Parity)) =
      fun e => ((p.1 e : ℕ) : Parity) :=
      funext fun e => congrArg (fun n : ℕ => (n:Parity)) (hUp e)
    have hR : (fun e => (orbitCurrent cap (complement p.2.val) e : Parity)) =
      fun e => ((cap e - (p.1 e : ℕ):ℕ) : Parity) :=
      funext fun e => congrArg (fun n : ℕ => (n:Parity)) (complement_current _ hUp e)
    refine ⟨?_,?_⟩
    · exact (parity_orbitCurrent src dst cap p.2.val).symm.trans
        ((congrArg (parity src dst) hQ).trans hS.1)
    · change parity (src ∘ Sigma.fst : Copies cap → V) (dst ∘ Sigma.fst) (complement p.2.val)=B
      exact (parity_orbitCurrent src dst cap (complement p.2.val)).symm.trans
        ((congrArg (parity src dst) hR).trans hS.2)
  · rintro ⟨u,c⟩
    have hu : upCount cap c.val=u := funext fun e => Fin.ext (c.property.1 e)
    apply Sigma.ext hu
    refine (Subtype.heq_iff_coe_eq ?_).2 rfl
    intro f
    change ((∀ e, orbitCurrent cap f e=(upCount cap c.val e:ℕ)) ∧
      splitSources src dst cap A B (upCount cap c.val)) ↔
      ((∀ e, orbitCurrent cap f e=(u e:ℕ)) ∧ splitSources src dst cap A B u)
    rw [hu]

theorem jointFiber_card (src dst : E → V) (cap : E → ℕ) (A B : V → Parity) (u : UpCount cap) :
    Nat.card (ColorFiber src dst cap A B u) =
      if splitSources src dst cap A B u then ∏ e, Nat.choose (cap e) (u e : ℕ) else 0 := by
  by_cases h : splitSources src dst cap A B u
  · rw [if_pos h,←orbitSplitProduct_card cap (fun e => (u e:ℕ))]
    exact Nat.card_congr
      { toFun := fun c => ⟨c.val,c.property.1⟩
        invFun := fun c => ⟨c.val,c.property,h⟩
        left_inv := fun _c => Subtype.ext rfl
        right_inv := fun _c => Subtype.ext rfl }
  · rw [if_neg h]
    have hEmpty : IsEmpty (ColorFiber src dst cap A B u) := ⟨fun c => h c.property.2⟩
    exact Nat.card_of_isEmpty

/-- Partition each exact two-source group by the first original current's
individual multiplicities. No omitted, duplicated, or cap-dependent fibers. -/
theorem jointSector_card_splits (src dst : E → V) (cap : E → ℕ) (A B : V → Parity) :
    Nat.card (sameGraphSectors src dst cap A B) =
      ∑ u : UpCount cap,
        if splitSources src dst cap A B u then ∏ e, Nat.choose (cap e) (u e : ℕ) else 0 := by
  have hfinite (u : UpCount cap) : Finite (ColorFiber src dst cap A B u) :=
    Finite.of_injective (fun c : ColorFiber src dst cap A B u => c.val) Subtype.val_injective
  let : ∀ u : UpCount cap, Finite (ColorFiber src dst cap A B u) := hfinite
  rw [Nat.card_congr (jointFiberEquiv src dst cap A B),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun u _ => jointFiber_card src dst cap A B u)

end SKCold.Current
end

#print axioms SKCold.Current.jointFiberEquiv
#print axioms SKCold.Current.jointSector_card_splits
