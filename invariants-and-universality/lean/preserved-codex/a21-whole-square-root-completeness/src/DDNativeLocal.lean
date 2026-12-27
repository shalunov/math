import DDNativeProductLimit

namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function Set MeasureTheory

abbrev TapePair (A : Type) := (Int → A) × (Int → A)

def equalOnRadius {A : Type} (K : Nat) (x y : TapePair A) : Prop :=
  ∀ t : Int, -(K:Int) ≤ t → t ≤ K → x.1 t = y.1 t ∧ x.2 t = y.2 t

theorem paired_cylinder_local {A : Type} [MeasurableSpace A]
    {s : Set (TapePair A)} (hs : s ∈ pairedCylinders Int A) :
    ∃ K : Nat, ∀ x y : TapePair A, equalOnRadius K x y → (x ∈ s ↔ y ∈ s) := by
  classical
  obtain ⟨u,hu,rfl⟩ := hs
  obtain ⟨I,S,_,rfl⟩ := (mem_measurableCylinders u).mp hu
  let K := I.sup fun i => (i.elim id id).natAbs
  refine ⟨K, ?_⟩
  intro x y h
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Int ⊕ Int => A)
  have fr (i : Int ⊕ Int) (hi : i ∈ I) : (i.elim id id).natAbs ≤ K :=
    Finset.le_sup (f:=fun i => (i.elim id id).natAbs) hi
  have wr (t : Int) (ht : t.natAbs ≤ K) : -(K:Int) ≤ t ∧ t ≤ K := by
    have H : (t.natAbs:Int) ≤ K := by exact_mod_cast ht
    have H₁ := Int.le_natAbs (a:=t)
    have H₂ := Int.le_natAbs (a:=-t)
    rw [Int.natAbs_neg] at H₂
    omega
  have he : I.restrict (e.symm x) = I.restrict (e.symm y) := by
    funext i
    rcases i with ⟨t | t,ht⟩
    · obtain ⟨l,r⟩ := wr t (fr (.inl t) ht)
      exact (h t l r).1
    · obtain ⟨l,r⟩ := wr t (fr (.inr t) ht)
      exact (h t l r).2
  change I.restrict (e.symm x) ∈ S ↔ I.restrict (e.symm y) ∈ S
  rw [he]

#print axioms paired_cylinder_local
end ToralAbC.Nested.Descent.Shift.Paired.Native
