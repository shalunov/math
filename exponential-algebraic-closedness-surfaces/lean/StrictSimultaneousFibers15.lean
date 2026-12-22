module
public import StrictGenericOpen15
public import StrictGenericFiber15

@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone
variable {K : Type} [Field K] [Algebra ℂ K] {n d r s : ℕ} {W : Set (Point n)}
    {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem one_projection_test (hc : ClosedG W) (hir : Irred W) (hq : Generic W q)
    (upper : ¬AtLeast W Prod.snd (d+1)) (A : Rows r n) (B : Rows s n) :
    ∃ P : MvPolynomial (Signals n) ℂ, aeval (values q) P ≠ 0 ∧ ∀ w : Point n,
      eval (signals w) P ≠ 0 → Dominant W (fun p => monMap A p.2) → d < r+s →
      ¬Dominant {p ∈ W | monMap A p.2 = monMap A w.2} (fun p => monMap B p.2) := by
  classical
  by_cases hd : Dominant W (fun p => monMap A p.2) ∧ d < r+s
  swap
  · exact ⟨1,by simp,fun _ _ h g => (hd ⟨h,g⟩).elim⟩
  let a := fun i => character (A i)
  let b := fun i => character (B i)
  have ind : AlgebraicIndependent ℂ (values q ∘ a) := indep_of_dominant hd.1
    (fun _ hf => q_project hc hq A (hf.comp (fun (x : Coord r → ℂ) i => x (.inr i)) (fun _ => Poly.x _)))
  have dep := character_overfull hc hir hq upper (Sum.elim (fun i => B i) (fun i => A i))
    (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_comm s r] using hd.2)
  have eq : (fun i => values q (character (Sum.elim (fun j => B j) (fun j => A j) i))) =
      values q ∘ Sum.elim b a := funext fun i => by cases i <;> rfl
  rw [eq] at dep
  obtain ⟨P,gen,mark⟩ := marked_fiber_equation hc hq a b ind dep
  exact ⟨P,gen,fun w h _ _ => mark w h⟩

abbrev MatrixTest (n : ℕ) := Σ r : ℕ, Σ s : ℕ, Rows r n × Rows s n

/-- Simultaneous generic fiber-dimension inequality, in the ambient coordinate
    language of EAC: at ONE complex point of W, every integral matrix of any
    rank controls the dimension of its ENTIRE character fiber. One may also
    prescribe any countable collection of nonempty principal opens on W. -/
theorem simultaneous_character_fibers {ι : Type} [Countable ι] (hc : ClosedG W) (hir : Irred W)
    (upper : ¬ AtLeast W Prod.snd (d+1)) (Q : ι → MvPolynomial (Signals n) ℂ)
    (hn : ∀ i, ∃ p ∈ W, eval (signals p) (Q i) ≠ 0) :
    ∃ w ∈ W, (∀ i, eval (signals w) (Q i) ≠ 0) ∧ ∀ k r (A : Rows k n), CharDim W A r →
      ∀ s, d < r+s → ¬ AtLeast {p ∈ W | monMap A p.2 = monMap A w.2} Prod.snd s := by
  classical
  apply with_generic hir
  intro K _ _ _ q hq
  let (t : ℕ) : Countable (Rows t n) := (inferInstance : Countable (Fin t → Fin n → ℤ))
  let _ : Countable (MatrixTest n) := by unfold MatrixTest; infer_instance
  choose P pn test using fun j : MatrixTest n => one_projection_test hc hir hq upper j.2.2.1 j.2.2.2
  have qn (i : ι) : aeval (values q) (Q i) ≠ 0 := by
    intro h
    obtain ⟨p,hp,hne⟩ := hn i
    exact hne ((signal_equations hc hq id (Q i)).mp h p hp)
  obtain ⟨w,hw,all⟩ := countable_generic_signal_open hc hq (Sum.elim Q P)
    (fun i => by cases i with | inl a => exact qn a | inr a => exact pn a)
  refine ⟨w,hw,fun i => all (.inl i),?_⟩
  rintro k r A ⟨iA,dom⟩ s big ⟨iB,domB⟩
  let A' : Rows r n := fun j => A (iA j)
  let B : Rows s n := fun j => (1 : Rows n n) (iB j)
  let T : MatrixTest n := ⟨r,s,A',B⟩
  apply test T w (all (.inr T)) dom big
  intro f hf hz x
  apply domB f hf _ x
  intro p hp
  have e : monMap B p.2 = fun j => p.2 (iB j) := funext fun j => congrFun (mon_one p.2) (iB j)
  exact (congrArg f e).symm.trans (hz p ⟨hp.1,funext fun j => congrFun hp.2 (iA j)⟩)

end EAC.ResultI.StrictCone
end
