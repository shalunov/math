module
public import JointGroupsMultiCyclicExact
public import TwoTorsionModulusExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical
open Function IU.Root.Ch17.JointGroups
noncomputable section

/-- Compare the designated guest with the fixed receiver through actual
cyclic words in the labelled summands. The two torsion coordinates are
tested at one common modulus, including the orders before labelling. -/
theorem two_anchor_cyclic_guest_readback {r : ℕ} {X : Fin r → Type}
    {A B : Fin r → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    {D : Type} [AddCommGroup D]
    (o : ∀ i, X i → ℕ) (f : MultilinearMap ℤ A D) (F : MultilinearMap ℤ B D)
    (a : ∀ i, MultiCyclicAxes o i →ₗ[ℤ] A i)
    (b : ∀ i, MultiCyclicAxes o i →ₗ[ℤ] B i)
    (hgen : ∀ y, F (fun i => b i (multicyclicGenerator o y i)) =
      f (fun i => a i (multicyclicGenerator o y i)))
    {s t : Fin r} (hst : s ≠ t) (m : ℕ)
    (x : ∀ i, A i) (y : ∀ i, B i)
    (hx : m • x s = 0 ∧ m • x t = 0)
    (hy : m • y s = 0 ∧ m • y t = 0)
    (w : ∀ i, MultiCyclicAxes o i)
    (hw : m • w s = 0 ∧ m • w t = 0)
    (ha : ∀ i, ∃ z, a i (w i) - x i = m • z)
    (hb : ∀ i, ∃ z, y i - b i (w i) = m • z) :
    F y = f x := by
  have HE : F.compLinearMap b = f.compLinearMap a :=
    finite_multicyclic_ext r X o _ _ hgen
  have hb' (i : Fin r) (hi : m • w i = 0) : m • b i (w i) = 0 := by rw [← map_nsmul,hi,map_zero]
  have ha' (i : Fin r) (hi : m • w i = 0) : m • a i (w i) = 0 := by rw [← map_nsmul,hi,map_zero]
  calc
    F y = F (fun i => b i (w i)) :=
      two_anchors_modular_replacement F m hst hy ⟨hb' s hw.1,hb' t hw.2⟩ hb
    _ = f (fun i => a i (w i)) := DFunLike.congr_fun HE w
    _ = f x :=
      two_anchors_modular_replacement f m hst ⟨ha' s hw.1,ha' t hw.2⟩ hx ha

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.two_anchor_cyclic_guest_readback
