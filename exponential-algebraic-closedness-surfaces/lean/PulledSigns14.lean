module
public import TemplateBase14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open Exact14 Geo SurfaceCount SurfaceSigns
variable {b : Bool} {I : Type} {p n r : ℕ}

def Bank.pull (D : Bank b p n) (f : (I → ℝ) → Space n → ℝ)
    (q : I ⊕ D.Param → ℝ) (u : Space p) :=
  f (q ∘ Sum.inl) (D.eval (q ∘ Sum.inr) u)

theorem Bank.pull_form (D : Bank b p n) {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) :
    SliceGraph b (D.pull f) := by
  intro α U q z y hq hz hy
  apply (exV (fun a v => (∀ j, D.eval (q a ∘ Sum.inr) (z a) j = v j) ∧
    f (q a ∘ Sum.inl) v = y a) ?_).congr
  · intro a
    change (∃ v, _ ∧ _) ↔ _
    constructor
    · rintro ⟨v,e,h⟩
      change f _ _ = _
      rw [funext e]; exact h
    exact fun h => ⟨_,fun _ => rfl,h⟩
  let v := freshV b U n
  refine (Form.all _ (fun j => D.form j (x := fun a => q a.1 ∘ Sum.inr)
    (fun k => old (hq (.inr k)) n) (z := fun a => z a.1) (fun k => old (hz k) n) (v j))).conj ?_
  exact hf (x := fun a => q a.1 ∘ Sum.inl) (fun k => old (hq (.inl k)) n) v (old hy n)

def twiceArg (z : Space 2) : Space 2 := fun i => 2*z i
/-- The sign of a derivative of the *actual composed height* evaluated at 2u,
not the derivative of the original height sampled along a nonlinear chart. -/
def cut (W : Finset (List (Fin 2))) (s : W → Fin 3) (height : Space 2 → ℝ)
    (base : Space 2 → Space 2) : Set (Space 2) :=
  {u | cube u ∧ ∀ w : W, sgn3 (SurfaceSigns.mixed (height ∘ base) w.val (twiceArg u)) = s w}

theorem sign_form_b {α : Type} {U : Set (α → ℂ)} (k : Fin 3) {u : α → ℝ} (hu : T b U u) :
    Form b U (fun a => sgn3 (u a) = k) := by
  fin_cases k
  · exact (lt hu (c 0)).congr fun a => by simp [sgn3]; split_ifs <;> norm_num at *
  · apply (eq hu (c 0)).congr
    intro a
    by_cases h : u a < 0
    · simp [sgn3,h,h.ne]
    simp [sgn3,h]
  apply (lt (c 0) hu).congr
  intro a
  by_cases h : u a < 0
  · simp [sgn3,h,not_lt.mpr h.le]
  by_cases h' : u a = 0
  · simp [sgn3,h']
  simp [sgn3,h,h',lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h')]

theorem Bank.cut_format_b (D : Bank b 2 2) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph b f) (W : Finset (List (Fin 2))) (s : W → Fin 3) :
    Format b (fun (q : I ⊕ D.Param → ℝ) => cut W s (f (q ∘ Sum.inl)) (D.eval (q ∘ Sum.inr))) := by
  let U := joint (parameters (I ⊕ D.Param)) (vars 2)
  have hq : V b U Prod.fst := fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hz : V b U Prod.snd := fun i => .var (.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  refine (Form.all _ (fun (j : Fin 2) => (lt (c 0) (hz j)).conj (lt (hz j) (c 1)))).conj (Form.all _ (fun (w : W) => ?_))
  apply (ex (fun a t => SurfaceSigns.mixed (D.pull f a.1) w.val (twiceArg a.2) = t ∧ sgn3 t = s w) ?_).congr
  · intro a; simp only [exists_eq_left']; rfl
  refine (SurfaceSigns.mixedForm (D.pull_form hf) w.val (wv hq) (fun j => Ruled.mul_term (c 2) (Uniform.w (hz j))) (fresh b U)).conj
    (sign_form_b (s w) (fresh b U))

theorem Bank.cut_format (D : Bank false 2 2) {f : (I → ℝ) → Space 2 → ℝ}
    (hf : SliceGraph false f) (W : Finset (List (Fin 2))) (s : W → Fin 3) :
    Format false (fun (q : I ⊕ D.Param → ℝ) => cut W s (f (q ∘ Sum.inl)) (D.eval (q ∘ Sum.inr))) := D.cut_format_b hf W s

theorem cut_box (W : Finset (List (Fin 2))) (s : W → Fin 3) (f : Space 2 → ℝ) (g : Space 2 → Space 2) :
    ∀ u ∈ cut W s f g, inBox u := fun u hu j => by
  simpa [abs_of_pos (hu.1 j).1] using (hu.1 j).2.le

theorem Exact14.GuardedCover.pad {r n k K B : ℕ} {X : Set (Space n)}
    (h : GuardedCover 2 r k B X) (le : k ≤ K) : GuardedCover 2 r K B X := by
  classical
  obtain ⟨g,hg,hc⟩ := h
  let e : Fin k ↪ Fin K := Fin.castLEEmb le
  let zero : Space 2 → Space n := fun _ _ => 0
  let f := Function.extend e g (fun _ => zero)
  have h0 (j : Fin n) : JetBound r B (fun u => zero u j) := by
    refine ⟨by simp [zero],fun _ _ => 0,?_,rfl,by simp⟩
    intro a h x y hx hy t ht
    simpa using hasDerivAt_const t (0:ℝ)
  refine ⟨f,?_,?_⟩
  · intro i j
    by_cases hi : ∃ l, e l = i
    · obtain ⟨l,rfl⟩ := hi
      simpa [f,e.injective.extend_apply] using hg l j
    simpa [f,Function.extend,hi] using h0 j
  intro z hz
  obtain ⟨i,hin,t,ht,he⟩ := hc z hz
  refine ⟨e i,?_,t,ht,?_⟩
  · intro v hv; simpa [f,e.injective.extend_apply] using hin v hv
  simpa [f,e.injective.extend_apply] using he

/-- Uniform exact-image cuts for every list of derivative words in a *fixed*
finite test and every instantiated chart in the original catalogue. The
count and derivative bound also precede all sign assignments. This is a
cut of the first pullback; no claim about jets *after* another reparametrization. -/
theorem postcomposition_cuts [Fintype I] {maps : Set (Space 2 → Space 2)} (cat : Catalogue false maps)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false f)
    (W : Finset (List (Fin 2))) {r : ℕ} (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x g, g ∈ maps → ∀ s : W → Fin 3, GuardedCover 2 r K B (cut W s (f x) g) := by
  classical
  obtain ⟨N,D,hD⟩ := cat
  let J := Fin N × (W → Fin 3)
  have get (j : J) : ∃ K B : ℕ, ∀ (q : I ⊕ (D j.1).Param → ℝ),
      GuardedCover 2 r K B (cut W j.2 (f (q ∘ Sum.inl)) ((D j.1).eval (q ∘ Sum.inr))) := by
    letI := (D j.1).finite
    obtain ⟨K,B,H⟩ := Exact14.planar scalar_false ((D j.1).cut_format hf W j.2) hr
    exact ⟨K,B,fun q => H q (cut_box W j.2 _ _)⟩
  choose num bound ok using get
  obtain ⟨K,hK⟩ := Finite.bddAbove_range num
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  refine ⟨K,B,?_⟩
  intro x g hg s
  obtain ⟨i,v,ev⟩ := hD g hg
  let j : J := (i,s)
  let q : I ⊕ (D i).Param → ℝ := Sum.elim x v
  have H : GuardedCover 2 r (num j) (bound j) (cut W s (f x) g) := by
    rw [← ev]
    exact ok j q
  exact (Exact14.GuardedCover.pad H (hK (mem_range_self j))).increase (hB (mem_range_self j))
end EAC.ResultI.Count.HP.Uniform.Trace14
end
