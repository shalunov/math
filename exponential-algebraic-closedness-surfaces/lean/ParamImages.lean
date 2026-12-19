module
public import Carriers
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

variable {n p b w r N : ℕ} {I : Type}

/-- Pure real-variable parametrization problem. The number of charts must
be uniform both in the member X of A and in the real parameter h. -/
def ImageCharts (p r : ℕ) (A : Set (Set (Space n))) (f : ℝ → Space n → I → ℝ) :=
  ∃ K : ℕ, ∀ X ∈ A, ∀ h : ℝ,
    ∃ g : Fin K → Space p → I → ℝ, (∀ l, BoundedChart r (g l)) ∧
      ∀ x ∈ X, (∀ i, |f h x i| ≤ 1) → ∃ l y, cube y ∧ g l y = f h x

def realInputs (n : ℕ) := timeVars (vars n)
def FormulaMap (f : ℝ → Space n → I → ℝ) :=
  ∀ i, Expr false (realInputs n) (fun z => (f z.1 z.2 i : ℂ))

abbrev Features (n p b : ℕ) := RowsOf p n × Box p b

def powers (h : ℝ) (x : Space n) (i : Features n p b) := scaled i.1 h x i.2

theorem powers_formula (n p b : ℕ) : FormulaMap (powers (n := n) (p := p) (b := b)) := by
  rintro ⟨s,a⟩
  let V := realInputs n
  have ht : Expr false V (fun z => (z.1:ℂ)) := .var (Or.inl rfl)
  have hx (j) : Expr false V (fun z => (z.2 j:ℂ)) :=
    .var (Or.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  have h := Expr.monExpr (b := false) (U := V)
    (v := fun z : ℝ × Space n => fun i => (z.2 (s i) : ℂ) / (z.1:ℂ))
    (fun i => (hx _).div ht) (code a)
  simp only [powers,scaled,monomial,Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_div]
  exact h

theorem powers_bounded {x : Space n} (hx : boundedInteger N w x) (hN : 0 < N)
    (i : Features n p b) : |powers ((N:ℝ)^w) x i| ≤ 1 := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [powers,scaled,monomial,Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro j _
  rw [abs_pow,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^w)]
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (hz _))

theorem component {g : Space p → Features n p b → ℝ} (hg : BoundedChart r g) (s : RowsOf p n) :
    BoundedChart r (fun y a => g y (s,a)) := by
  obtain ⟨D,hd,he,hb⟩ := hg
  exact ⟨fun a => D (s,a),fun a => hd _,fun a => he _,fun a => hb _⟩

/-- All row selections use a common chart and the same small cube.
Only one factor N^p is spent, regardless of the number of row selections. -/
theorem joint_cut {g : Space p → Features n p (side p w) → ℝ}
    (hg : BoundedChart (order p w) g) (hn : threshold p w ≤ N) :
    ∃ Y : (Fin p → Fin N) → Set (Space n),
      (∀ i, Y i ∈ carriers n p (side p w)) ∧
      ∀ x, boundedInteger N w x → (∃ y, cube y ∧ g y = powers ((N:ℝ)^w) x) → ∃ i, x ∈ Y i := by
  classical
  have hN : 0 < N := lt_of_lt_of_le (by unfold threshold; positivity) hn
  choose c hc he using fun s => polynomial_cover s (component hg s) hn
  refine ⟨fun i => carrier (fun s => c s i),fun i => ⟨_,fun s => hc s i,rfl⟩,?_⟩
  rintro x hx ⟨y,hy,hg'⟩
  obtain ⟨i,hi⟩ := center_cover hN hy
  exact ⟨i,fun s => he s x hx i ⟨y,hy,hi,funext fun a => congrFun hg' (s,a)⟩⟩

theorem cover_family {A : Set (Set (Space n))}
    (h : ImageCharts p (order p w) A (powers (b := side p w) (p := p))) :
    ∃ K : ℕ, ∀ N : ℕ, threshold p w ≤ N → ∀ X ∈ A,
      ∃ Y : Fin K × (Fin p → Fin N) → Set (Space n),
        (∀ i, Y i ∈ carriers n p (side p w)) ∧
        ∀ x ∈ X, boundedInteger N w x → ∃ i, x ∈ Y i := by
  classical
  obtain ⟨K,h⟩ := h
  refine ⟨K,fun N hn X hX => ?_⟩
  have hN : 0 < N := lt_of_lt_of_le (by unfold threshold; positivity) hn
  obtain ⟨g,hg,hh⟩ := h X hX ((N:ℝ)^w)
  choose Y hY hc using fun l => joint_cut (hg l) hn
  refine ⟨fun i => Y i.1 i.2,fun i => hY _ _,fun x hx hz => ?_⟩
  obtain ⟨l,y,hy,he⟩ := hh _ hx (powers_bounded hz hN)
  obtain ⟨i,hi⟩ := hc l x hz ⟨y,hy,he⟩
  exact ⟨(l,i),hi⟩

end EAC.ResultI.Count.HP
end
