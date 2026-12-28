import IU1636Arity

/-! An internal address bijection for all bits of a tuple.
The address bijection is an actual set of ordered pairs. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

namespace SectionName
variable {F X Y : ∀ V : Ultra A, Obj V}

theorem surjective (f : SectionName F) (x : SectionName X) (y : SectionName Y) :
    Local (fun V => Surj (F V) (X V) (Y V)) := by
  unfold Surj
  exact (f.arrow x y).and (Local.all fun b => ((raw b).belongs y).imp
    (Local.ex fun a => ((raw a).belongs x).and (f.edge (raw a) (raw b))))

theorem injective (f : SectionName F) (x : SectionName X) (y : SectionName Y) :
    Local (fun V => Inj (F V) (X V) (Y V)) := by
  unfold Inj
  exact (f.arrow x y).and (Local.all fun a => ((raw a).belongs x).imp
    (Local.all fun b => ((raw b).belongs x).imp (Local.all fun z =>
      (f.edge (raw a) (raw z)).imp ((f.edge (raw b) (raw z)).imp ((raw a).equal (raw b))))))

theorem equip (x : SectionName X) (y : SectionName Y) :
    Local (fun V => Equip (X V) (Y V)) := by
  unfold Equip
  exact Local.ex fun f => ((raw f).surjective x y).and ((raw f).injective x y)
end SectionName

theorem Listing.relabel {I : Name A} {J K : Type} {r : J → Name A}
    (h : Listing I r) (f : K ≃ J) : Listing I (r ∘ f) := by
  refine ⟨fun x => ?_,fun i j ne => h.apart _ _ (fun e => ne (f.injective e))⟩
  rw [h.covers]
  exact le_antisymm (iSup_le fun j => le_iSup_of_le (f.symm j) (by simp))
    (iSup_le fun i => le_iSup (fun j => beq x (r j)) (f i))

def BitIndex {V : Ultra A} (I : Obj V) := Equip (product I (naturals V)) (naturals V)

theorem bit_numbering {I : Name A} {J : Type} [Nonempty J] [Countable J]
    {r : J → Name A} (h : Listing I r) :
    BitIndex (obj U I) := by
  let _ := Classical.choice (nonempty_encodable (J × ℕ))
  let _ := Denumerable.ofEncodableOfInfinite (J × ℕ)
  unfold BitIndex
  change Equip (product (obj U I) (obj U (omegaName A))) (obj U (omegaName A))
  rw [prod_obj]
  exact zip_equiv U (h.crossed num_list) (num_list.relabel (Denumerable.eqv (J × ℕ)))

theorem finite_numbering (U : Ultra A) (n : Obj U) (hn : n ∈ omega U) :
    BitIndex (adj n n) := by
  refine Local.finite (S := fun _ a => BitIndex (adj a a)) ?_ ?_ U n hn
  · intro x
    exact (((SectionName.raw x).insert (.raw x)).cart .nat).equip .nat
  · intro i V
    rw [adj_at]
    exact bit_numbering (position_list (i+1))

theorem infinite_numbering (U : Ultra A) : BitIndex (omega U) := bit_numbering finite_list
end IU.Model1636.Extension
