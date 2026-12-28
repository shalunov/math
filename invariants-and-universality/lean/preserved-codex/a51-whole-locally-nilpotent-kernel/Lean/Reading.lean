module

public import Monomials

/-!
After the tuple of pivot residues is fixed, each successive division
in a coordinate reduction agrees on the sample with a rational polynomial
of bounded degree. Its denominator is a chart constant.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {d h k n : ℕ} {G : Type*} [Group G] {I : Type} {v : I → Vec h}
  {m : Scheme G d} {x y : I → Vec d} {r : Table d}

theorem Complexity.const (v : I → Vec h) (k : ℕ) (z : Vec d) :
    Complexity v k (fun _ => z) := fun _ => .const _

theorem Complexity.larger (a : Complexity v k x) (e : k ≤ n) : Complexity v n x :=
  fun i => (a i).larger e

def fullPair (d : ℕ) : Vars (Vec d × Vec d) :=
  range (fun i x => (x.1 i : ℚ)) ∪ range (fun i x => (x.2 i : ℚ))

theorem Scheme.degreeMult (m : Scheme G d) (h : ℕ) : ∃ b : ℕ,
    ∀ {I : Type} (v : I → Vec h) (k : ℕ) (x y : I → Vec d),
      Complexity v k x → Complexity v k y →
      Complexity v (k*b) (fun i => m.mult (x i) (y i)) := by
  have t : Regular (fullPair d) (fun z => m.mult z.1 z.2) :=
    m.mulReg (z := Prod.fst) (w := Prod.snd)
      (fun i => Form.var (.inl ⟨i,rfl⟩)) (fun i => Form.var (.inr ⟨i,rfl⟩))
  obtain ⟨b,w⟩ := t.degree (h := h)
  refine ⟨b,?_⟩
  intro I v k x y px py
  apply w v (fun i => (x i,y i)) k
  rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact px j
  exact py j

theorem Scheme.degreePower (m : Scheme G d) (h : ℕ) : ∃ b : ℕ,
    ∀ {I : Type} (v : I → Vec h) (k : ℕ) (u : I → ℤ) (z : Vec d),
      Degree v k (fun i => u i) → Complexity v (k*b) (fun i => m.power (u i) z) := by
  have t : Regular (time (axes d)) (fun z => m.power z.1 z.2) :=
    m.powReg (z := Prod.snd) clock (fun j => ((Regular.axes d) j).fixed)
  obtain ⟨b,w⟩ := t.degree (h := h)
  refine ⟨b,?_⟩
  intro I v k u z p
  apply w v (fun i => (u i,z)) k
  rintro _ (rfl|⟨_,⟨j,rfl⟩,rfl⟩)
  · exact p
  exact .const (z j)

def residue (r : Table d) (x : Vec d) : Vec d :=
  fun i => if r i i = 0 then 0 else x i

theorem residue_size {s : ℕ} (hr : Short s r) {x : Vec d} (p : Reduced r x) :
    Size s (residue r x) := by
  intro i
  rw [residue]
  split
  · exact Nat.zero_le _
  next h => exact (p i h).trans (hr i i)

theorem readExponent (m : Scheme G d) (p : Starts r) (j : Fin d) (x : Vec d) :
    ((-(run m r false x j.val j / r j j) : ℤ) : ℚ) =
    ((residue r (trim m r x) j : ℚ) - (run m r false x j.val j : ℚ)) / (r j j : ℚ) := by
  by_cases u : r j j = 0
  · simp [u]
  rw [residue,ite_eq_right u,trim,run_after p j.isLt]
  apply (eq_div_iff (by exact_mod_cast u : (r j j : ℚ) ≠ 0)).mpr
  rw [← Int.cast_mul,← Int.cast_sub,Int.cast_inj,Int.emod_def]
  ring

theorem Scheme.degreeRun (m : Scheme G d) (h k n : ℕ) : ∃ b : ℕ,
    ∀ {I : Type} (v : I → Vec h) (r : Table d), Starts r → ∀ x : I → Vec d,
      Complexity v k x → ∀ tag : Vec d, (∀ i, residue r (trim m r (x i)) = tag) →
      Complexity v b (fun i => run m r false (x i) n) := by
  induction n with
  | zero => exact ⟨k,fun _ _ _ _ a _ _ => a⟩
  | succ n ih =>
    obtain ⟨c,w⟩ := ih
    by_cases l : n < d
    · let j : Fin d := ⟨n,l⟩
      obtain ⟨b,mul⟩ := m.degreeMult h
      obtain ⟨t,pow⟩ := m.degreePower h
      refine ⟨max c (c*t)*b,?_⟩
      intro I v r p x a tag z
      let y (i) := run m r false (x i) n
      have u : Complexity v c y := w v r p x a tag z
      have div : Degree v c (fun i => ((-(y i j / r j j) : ℤ) : ℚ)) := by
        refine (((Degree.const (tag j)).sub (u j)).scale (r j j : ℚ)⁻¹).congr fun i => ?_
        rw [← z i,← show run m r false (x i) j.val = y i from rfl,readExponent m p,
          div_eq_mul_inv,mul_comm]
      have q := pow v c (fun i => -(y i j / r j j)) (r j) div
      have r' := mul v _ _ _ (u.larger (le_max_left c (c*t))) (q.larger (le_max_right _ _))
      simpa only [run,dite_eq_left l,op,Bool.false_eq_true,ite_false,j,y] using r'
    exact ⟨c,fun v r p x a tag z => by
      simpa only [run,dite_eq_right l] using w v r p x a tag z⟩

/-- The coefficient bound is independent of the pivot words, the
translations, the denominators and the sample. -/
theorem Scheme.readDegree (m : Scheme G d) {f : Vec h → Vec d} (p : Regular (axes h) f) :
    ∃ k : ℕ, ∀ {I : Type} (v : I → Vec h) (r : Table d), Starts r → ∀ z tag : Vec d,
      (∀ i, residue r (trim m r (m.mult (f (v i)) z)) = tag) →
      Complexity v k (fun i => trim m r (m.mult (f (v i)) z)) := by
  obtain ⟨b,a⟩ := p.degree (h := h)
  obtain ⟨u,mul⟩ := m.degreeMult h
  obtain ⟨k,w⟩ := m.degreeRun h (1*b*u) d
  refine ⟨k,?_⟩
  intro I v r hr z tag eq
  have e : Complexity v (1*b) (fun i => f (v i)) := a v v 1 (by
    rintro _ ⟨j,rfl⟩
    exact Degree.coord v _)
  exact w v r hr _ (mul _ _ _ _ e (.const _ _ z)) tag eq

end Weiss.Box
