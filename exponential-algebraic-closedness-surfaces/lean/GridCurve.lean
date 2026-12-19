module
public import GridCells
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.ResultI.Count.Grid

variable {d e : ℕ} {f g : ℤ → ℝ}

theorem Rep.const (x : ℝ) : Rep 0 (fun _ => x) := ⟨C x,by simp,fun _ => eval_C⟩

theorem Rep.linear (x u : ℝ) : Rep 1 (fun i => x + (i : ℝ)*u) := by
  refine ⟨C x + X*C u, (natDegree_add_le ..).trans (max_le (by simp) ?_),fun i => by simp; ring⟩
  exact (natDegree_mul_le ..).trans (by simp)

theorem Rep.add (hf : Rep d f) (hg : Rep e g) : Rep (max d e) (fun i => f i + g i) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p+q,(natDegree_add_le ..).trans (max_le_max hp hq),fun i => by rw [eval_add,h,k]⟩

theorem Rep.sub (hf : Rep d f) (hg : Rep e g) : Rep (max d e) (fun i => f i - g i) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p-q,(natDegree_sub_le ..).trans (max_le_max hp hq),fun i => by rw [eval_sub,h,k]⟩

theorem Rep.mul (hf : Rep d f) (hg : Rep e g) : Rep (d+e) (fun i => f i * g i) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p*q,(natDegree_mul_le ..).trans (Nat.add_le_add hp hq),fun i => by rw [eval_mul,h,k]⟩

def ComplexRep (d : ℕ) (F : ℤ → ℂ) :=
  Rep d (fun i => (F i).re) ∧ Rep d (fun i => (F i).im)

theorem ComplexRep.lin (x y : ℂ) : ComplexRep 1 (fun i => x + (i:ℂ)*y) := by
  simpa [ComplexRep,Complex.mul_re,Complex.mul_im] using
    And.intro (Rep.linear x.re y.re) (Rep.linear x.im y.im)

theorem ComplexRep.mul {F G : ℤ → ℂ} (h : ComplexRep d F) (k : ComplexRep e G) :
    ComplexRep (d+e) (fun i => F i * G i) := by
  simpa only [ComplexRep,Complex.mul_re,Complex.mul_im,max_self] using
    And.intro ((h.1.mul k.1).sub (h.2.mul k.2)) ((h.1.mul k.2).add (h.2.mul k.1))

theorem axis_degree (Q : Bi) : ∃ d, ∀ x y u v : ℂ,
    ComplexRep d (fun i => bi Q (x + (i:ℂ)*u) (y + (i:ℂ)*v)) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun _ _ _ _ => ?_⟩
    simpa [bi,ComplexRep] using And.intro (Rep.const a.re) (Rep.const a.im)
  | add p q h k =>
    obtain ⟨d,h⟩ := h
    obtain ⟨e,k⟩ := k
    refine ⟨max d e,fun x y u v => ?_⟩
    specialize h x y u v
    specialize k x y u v
    simpa only [bi,map_add,ComplexRep,Complex.add_re,Complex.add_im] using
      And.intro (h.1.add k.1) (h.2.add k.2)
  | mul_X p j h =>
    obtain ⟨d,h⟩ := h
    refine ⟨d+1,fun x y u v => ?_⟩
    cases j
    · simpa [bi] using (h x y u v).mul (ComplexRep.lin x u)
    · simpa [bi] using (h x y u v).mul (ComplexRep.lin y v)

theorem grid_nonzero (Q : Bi) (hn : Q ≠ 0) (u v : ℂ) :
    ∃ i j : ℤ, bi Q (u+i*turn) (v+j*turn) ≠ 0 := by
  by_contra! hh
  have hi := infinite_range_of_injective (Int.cast_injective (α := ℂ))
  apply hn
  apply MvPolynomial.funext
  intro p
  rw [map_zero]
  have hx (x : ℂ) (j : ℤ) : bi Q x (v+j*turn) = 0 := by
    have h := line_zero Q u (v+j*turn) turn 0 hi (by
      rintro _ ⟨i,rfl⟩
      simpa using hh i j) ((x-u)/turn)
    simpa [div_mul_cancel₀ _ turn_ne] using h
  have h := line_zero Q (p false) v 0 turn hi (by
    rintro _ ⟨j,rfl⟩
    simpa using hx (p false) j) ((p true-v)/turn)
  have he : (fun i : Bool => if i then p true else p false) = p := by funext i; cases i <;> rfl
  simpa [div_mul_cancel₀ _ turn_ne,bi,MvPolynomial.aeval_eq_eval,he] using h

theorem grid_equation (Q : Bi) (hn : Q ≠ 0) :
    ∃ d : ℕ, ∀ u v : ℂ, ∃ f : ℤ → ℤ → ℝ, Axis d d f ∧ (∃ i j, f i j ≠ 0) ∧
      ∀ i j : ℤ, bi Q (u+i*turn) (v+j*turn) = 0 → f i j = 0 := by
  obtain ⟨d,h⟩ := axis_degree Q
  refine ⟨d,fun u v => ?_⟩
  let g : ℤ → ℤ → ℂ := fun i j => bi Q (u+i*turn) (v+j*turn)
  have h₁ (j : ℤ) : ComplexRep d (fun i => g i j) := by
    simpa only [g,mul_zero,add_zero] using h u (v+j*turn) turn 0
  have h₂ (i : ℤ) : ComplexRep d (g i) := by
    simpa only [g,mul_zero,add_zero] using h (u+i*turn) v 0 turn
  obtain ⟨i,j,he⟩ := grid_nonzero Q hn u v
  by_cases hh : (g i j).re = 0
  · have hi : (g i j).im ≠ 0 := fun hz => he (Complex.ext hh hz)
    exact ⟨fun l k => (g l k).im,⟨fun k => (h₁ k).2,fun l => (h₂ l).2⟩,
      ⟨i,j,hi⟩,fun i j e => congrArg Complex.im e⟩
  exact ⟨fun l k => (g l k).re,⟨fun k => (h₁ k).1,fun l => (h₂ l).1⟩,
    ⟨i,j,hh⟩,fun i j e => congrArg Complex.re e⟩

end EAC.ResultI.Count.Grid
end
