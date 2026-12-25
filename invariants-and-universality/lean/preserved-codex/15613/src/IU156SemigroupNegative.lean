module
public import IU156Associative
public import IU156Subalgebra
public import IU156Words

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

variable {S T X : Type u}

/-- Every word commutes with a zero-preserving multiplication map. -/
theorem Word.map_eval [SemigroupWithZero S] [SemigroupWithZero T]
    (e : T → S) (hz : e 0 = 0) (hm : ∀ x y, e (x * y) = e x * e y)
    (v : ℕ → T) (w : Word) : e (w.eval v) = w.eval (e ∘ v) := by
  induction w with
  | zero => exact hz
  | var => rfl
  | mul p q ih jh => rw [eval,hm,ih,jh,eval]

theorem Models.sub_power [SemigroupWithZero S] [SemigroupWithZero T]
    {E : Set (Word × Word)} (hS : Models E S) (e : T ↪ (X → S))
    (hz : e 0 = 0) (hm : ∀ x y, e (x * y) = e x * e y) : Models E T := by
  intro p hp v
  apply e.injective
  funext i
  have hmap := Word.map_eval (fun x => e x i) (congrFun hz i) (fun x y => congrFun (hm x y) i) v
  exact (hmap p.1).trans ((hS p hp _).trans (hmap p.2).symm)

/-- Theorem 15.6.1, fourth row, negative implication. A nonzero triple
    in any member suffices. Only the guest has a named zero. -/
theorem semigroup_negative {c d : Cardinal.{u}} (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    {E : Set (Word × Word)} [SemigroupWithZero S] (hS : Models E S)
    (a z b : S) (hne : a * z * b ≠ 0)
    {I : Type u} (H : I → Type u) [∀ i, Semigroup (H i)]
    (hH : ∀ i, Cardinal.mk (H i) ≤ c)
    (hcover : ∀ (T : Type u) [SemigroupWithZero T], Cardinal.mk T ≤ c → Models E T →
      ∃ i, ∃ e : T ↪ H i, ∀ x y, e (x * y) = e x * e y) :
    2 ^ d ≤ Cardinal.mk I := by
  apply assoc_lower hc huc hd hdc hlarge L H hH
  intro f
  obtain ⟨t,ht⟩ := assoc_realize f a z b hne
  have hsize : Cardinal.mk (insert 0 (tupleEntries t) : Set (Run f → S)) ≤ c := by
    exact Cardinal.mk_insert_le.trans
      ((add_le_add (tupleEntries_card hc.1 t) (Cardinal.one_le_aleph0.trans hc.1)).trans_eq
        (Cardinal.add_eq_self hc.1))
  obtain ⟨T,hsub,hprod,hcard⟩ := generated_binary_card (· * ·) hc.1 hsize
  let : SemigroupWithZero T :=
    { zero := ⟨0,hsub (Set.mem_insert _ _)⟩
      mul := fun x y => ⟨x.val * y.val,hprod _ x.property _ y.property⟩
      mul_assoc := fun x y z => Subtype.ext (mul_assoc x.val y.val z.val)
      zero_mul := fun x => Subtype.ext (zero_mul x.val)
      mul_zero := fun x => Subtype.ext (mul_zero x.val) }
  let e : T ↪ (Run f → S) := ⟨Subtype.val,Subtype.val_injective⟩
  have hT : Models E T := hS.sub_power e rfl (fun _ _ => rfl)
  let s : IntervalOrdinal c → Fin 9 → T :=
    fun i j => ⟨t i j,hsub (Set.mem_insert_of_mem _ ⟨(i,j),rfl⟩)⟩
  have hs := assoc_restrict (t := s) e (fun _ _ => rfl) (f := f) ht
  obtain ⟨i,m,hm⟩ := hcover T hcard hT
  exact ⟨i,_,assoc_map hs m hm⟩

#print axioms Models.sub_power
#print axioms semigroup_negative
end
end IU.Root.Ch17.JointGroups.Boundary
