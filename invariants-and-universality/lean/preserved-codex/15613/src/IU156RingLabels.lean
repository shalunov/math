module
public import IU156RingPresentation

/-! Theorem 15.6.1, p. 298. The guest lifts pass the label tests. -/
@[expose] public section
open scoped Cardinal DirectSum Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Integral.Bounded
open SemigroupTests (Label)
noncomputable section

variable {c : Cardinal.{u}} {E : Theory} {A : Type u} [NonUnitalRing A]
variable {I : Type u} [DecidableEq I] {n : I → ℕ}

theorem order_dvd {m : ℤ} (h : ∀ x : ⨁ i, IntCyclic (n i), m • x = 0) (i : I) :
    (n i : ℤ) ∣ m := by
  have hi := congrArg (fun x : ⨁ i, IntCyclic (n i) => x i) (h (gen n i))
  change m • (gen n i) i = 0 at hi
  rw [gen,DirectSum.of_eq_same,← intCyclicCoe_as_zsmul] at hi
  exact Int.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp hi)

def reads (r : Label c → Label c → D c E) : Prop :=
  ∀ (I : Type u), Cardinal.mk I ≤ c →
    ∀ w : I → I → D c E, ∃ e : I ↪ Label c, ∀ i j, r (e i) (e j) = w i j

/-- Lift the generators g_i, then store z_i = s(h_i g_i) and t_ii = s(g_i²).
For i ≠ j the two entries pass the simultaneous order and pair tests. -/
theorem guest_labels {r : Label c → Label c → D c E} (hr : reads r)
    (hA : RingModels E A) (h3 : ∀ x y z : A, x * y * z = 0)
    (s : squareLayer A →+ D c E) (hI : Cardinal.mk I ≤ c)
    (φ : (⨁ i, IntCyclic (n i)) ≃+ V A)
    (g : I → A) (hg : ∀ i, π A (g i) = φ (gen n i))
    (hmem : ∀ i, (n i : ℤ) • g i ∈ squareLayer A)
    (B : V A →+ V A →+ D c E)
    (hB : ∀ x y, B (π A x) (π A y) = s ⟨x * y,product_mem x y⟩) :
    ∃ e : I ↪ Letter c E, (∀ i, n i = (e i).h) ∧
      (∀ i, (e i).z = s ⟨(n i : ℤ) • g i,hmem i⟩) ∧
      ∀ i j, F r (basis (e i)) (basis (e j)) = B (π A (g i)) (π A (g j)) := by
  have hd (i : I) : (n i : ℤ) ∣ (modulus E : ℤ) := by
    apply order_dvd _ i
    intro x
    apply φ.injective
    rw [map_zsmul,map_zero,(modulus_layers hA h3).2]
  let w (i j : I) := B (π A (g i)) (π A (g j))
  obtain ⟨tag,htag⟩ := hr I hI w
  have kill (i : I) : (n i : ℤ) • π A (g i) = 0 := by
    rw [hg,← map_zsmul,gen_killed,map_zero]
  have kl (i j : I) : (n i : ℤ) • w i j = 0 := by
    dsimp only [w]
    rw [← AddMonoidHom.zsmul_apply,← map_zsmul,kill,map_zero]
    rfl
  have kr (i j : I) : (n j : ℤ) • w i j = 0 := by
    dsimp only [w]
    rw [← map_zsmul,kill,map_zero]
  obtain ⟨hu,hp⟩ := (integral_tests h3).mp hA
  have test (i j : I) (p : ℤ × ℤ) (h : p ∈ pairs E) :
      p.1 • w i j + p.2 • w j i = 0 := by
    dsimp only [w]
    rw [hB,hB,← map_zsmul,← map_zsmul,← map_add]
    exact (congrArg s (Subtype.ext (hp p h (g i) (g j)) : _ = (0 : squareLayer A))).trans
      (map_zero s)
  have unaryTest (i : I) (p : ℤ × ℤ) (h : p ∈ unary E) :
      (p.1 / (n i : ℤ)) • s (⟨(n i : ℤ) • g i,hmem i⟩ : squareLayer A) = p.2 • w i i := by
    dsimp only [w]
    rw [hB,← map_zsmul,← map_zsmul]
    apply congrArg s
    apply Subtype.ext
    change (p.1 / (n i : ℤ)) • ((n i : ℤ) • g i) = p.2 • (g i * g i)
    rw [smul_smul,Int.ediv_mul_cancel ((hd i).trans (modulus_dvd h)),hu p h]
  let e : I ↪ Letter c E :=
    ⟨fun i => ⟨tag i,n i,s ⟨_,hmem i⟩,w i i,hd i,kl i i,test i i,unaryTest i⟩,
      fun _ _ h => tag.injective (congrArg Letter.name h)⟩
  have ho (i j : I) : ok r (e i) (e j) := by
    change ((n i : ℤ) • r (tag i) (tag j) = 0 ∧ (n j : ℤ) • r (tag i) (tag j) = 0) ∧
      ∀ p ∈ pairs E, p.1 • r (tag i) (tag j) + p.2 • r (tag j) (tag i) = 0
    rw [htag,htag]
    exact ⟨⟨kl i j,kr i j⟩,test i j⟩
  refine ⟨e,fun _ => rfl,fun _ => rfl,fun i j => ?_⟩
  by_cases he : i = j
  · subst j
    exact F_diag r (e i)
  · rw [F_entry,entry,ite_eq_right (e.injective.ne he),ite_eq_left (And.intro (ho i j) (ho j i))]
    exact htag i j

#print axioms order_dvd
#print axioms guest_labels
end
end IU.Root.Ch17.JointGroups.Boundary.Integral.Bounded
