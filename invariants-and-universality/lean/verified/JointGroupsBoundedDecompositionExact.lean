module
public import JointGroupsPrimeSplitExact
public import JointGroupsCoprimeSplitExact
public import JointGroupsCyclicSumProductExact
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def CyclicDecompAt (A : Type u) [AddCommGroup A] (b : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (ord : I → ℕ), Cardinal.mk I ≤ b ∧ Nonempty ((⨁ i, IntCyclic (ord i)) ≃+ A)

theorem cyclicDecompAt_congr {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {b : Cardinal.{u}} (e : A ≃+ B) : CyclicDecompAt A b → CyclicDecompAt B b := by
  rintro ⟨I,ord,hI,⟨f⟩⟩
  exact ⟨I,ord,hI,⟨f.trans e⟩⟩

theorem cyclicDecompAt_prod {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hA : CyclicDecompAt A b) (hB : CyclicDecompAt B b) :
    CyclicDecompAt (A × B) b := by
  obtain ⟨I,n,hi,⟨ei⟩⟩ := hA
  obtain ⟨J,m,hj,⟨ej⟩⟩ := hB
  refine ⟨I ⊕ J,Sum.elim n m,?_,⟨(sumCyclicEquivProd n m).trans (AddEquiv.prodCongr ei ej)⟩⟩
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hi hj).trans_eq (Cardinal.add_eq_self hb)

theorem cyclicDecompAt_subsingleton (A : Type u) [AddCommGroup A] [Subsingleton A] (b : Cardinal.{u}) :
    CyclicDecompAt A b :=
  ⟨PEmpty, PEmpty.elim, by simp,
    ⟨AddEquiv.ofBijective (0 : (⨁ i : PEmpty.{u+1}, IntCyclic (PEmpty.elim i)) →+ A)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0,Subsingleton.elim _ _⟩⟩⟩⟩

theorem prime_power_cyclicDecompAt {p : ℕ} (hp : p.Prime) (n : ℕ) {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (A : Type u) [AddCommGroup A] (hA : Cardinal.mk A ≤ b) (hk : ∀ x : A, (p^n : ℕ) • x = 0) :
    CyclicDecompAt A b := by
  induction n generalizing A with
  | zero =>
    have ht (x : A) : x = 0 := by simpa only [pow_zero,one_nsmul] using hk x
    let : Subsingleton A := ⟨fun x y => (ht x).trans (ht y).symm⟩
    exact cyclicDecompAt_subsingleton A b
  | succ n ih =>
    obtain ⟨I,K,⟨e⟩,hi,hK⟩ := prime_bounded_split hp n hk
    have hK' : Cardinal.mk K ≤ b := (Cardinal.mk_subtype_le _).trans hA
    have h₁ : CyclicDecompAt K b := ih K hK' hK
    have h₂ : CyclicDecompAt (⨁ _ : I, IntCyclic (p^(n+1))) b :=
      ⟨I,fun _ => p^(n+1),hi.trans hA,⟨AddEquiv.refl _⟩⟩
    exact cyclicDecompAt_congr e (cyclicDecompAt_prod hb h₁ h₂)

theorem bounded_torsion_cyclicDecompAt (n : ℕ) (hn : 0 < n) {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (A : Type u) [AddCommGroup A] (hA : Cardinal.mk A ≤ b) (hk : ∀ x : A, n • x = 0) :
    CyclicDecompAt A b := by
  induction n using Nat.recOnPrimeCoprime generalizing A with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | prime_pow p n hp => exact prime_power_cyclicDecompAt hp n hb A hA hk
  | coprime a c ha hc hcop iha ihc =>
    obtain ⟨E⟩ := coprime_killed_split hcop hk
    have ea : CyclicDecompAt (killedBy A a) b :=
      iha (Nat.zero_lt_of_lt ha) (killedBy A a) ((Cardinal.mk_subtype_le _).trans hA)
        (fun x => Subtype.ext (mem_killedBy.mp x.property))
    have ec : CyclicDecompAt (killedBy A c) b :=
      ihc (Nat.zero_lt_of_lt hc) (killedBy A c) ((Cardinal.mk_subtype_le _).trans hA)
        (fun x => Subtype.ext (mem_killedBy.mp x.property))
    exact cyclicDecompAt_congr E (cyclicDecompAt_prod hb ea ec)

#print axioms bounded_torsion_cyclicDecompAt
end
end IU.Root.Ch17.JointGroups
