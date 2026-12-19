module
public import Height7
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

/-- Possible failures of geometric inputs to the dimension induction.
There are no rational points, heights, paths or label counts in these inputs. -/
def GeometryFault (n w p : ℕ) :=
  (∃ A : Set (Set (Space n)), Family true A ∧ (∀ X ∈ A, DimLE p X) ∧
    FormulaMap (powers (n := n) (p := p) (b := side p w)) ∧
    ¬ ImageCharts p (order p w) A (powers (p := p) (b := side p w))) ∨
  (Family false (carriers n p (side p w)) ∧
    (∀ Y ∈ carriers n p (side p w), DimLE p Y) ∧ ¬ NashCover p (carriers n p (side p w))) ∨
  (∃ A B : Set (Set (Space n)), Family true A ∧ (∀ X ∈ A, DimLE p X) ∧
    Family false B ∧ (∀ Z ∈ B, DimLE p Z ∧ Regular Z) ∧ ¬ OpenCut p A B)

variable {n p w : ℕ} {α J : Type} {S : Set (Space n)} {g : Space n → α}

theorem dimension_induction (h : ∀ j ≤ p, ¬ GeometryFault n w j)
    (hc : NoVariation S g) (A : Set (Set (Space n))) (hA : Family true A)
    (hd : ∀ X ∈ A, DimLE p X) : Growth p w A S g := by
  induction p using Nat.strong_induction_on generalizing A with
  | h p ih =>
    have hg := h p le_rfl
    have hp : ImageCharts p (order p w) A (powers (p := p) (b := side p w)) :=
      by_contra fun h' => hg (Or.inl ⟨A,hA,hd,powers_formula n p (side p w),h'⟩)
    have hn : NashCover p (carriers n p (side p w)) := by
      by_contra h'
      apply hg (Or.inr (Or.inl ⟨family_carriers ..,?_,h'⟩))
      rintro _ ⟨c,hc',rfl⟩
      exact carrier_dim hc'
    have hr := refine_family (A := A) hn (fun B hB hZ =>
      by_contra fun h' => hg (Or.inr (Or.inr ⟨A,B,hA,hd,hB,hZ,h'⟩)))
    apply propagate hr hc hp
    intro C hC hl
    cases p with
    | zero =>
      refine ⟨0,0,fun N _ X hx _ s hs => ?_⟩
      have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun x h => by
        obtain ⟨y,hy,_⟩ := hs x h
        rw [lower_zero (hl X hx)] at hy
        exact hy
      simp [he]
    | succ p =>
      exact ih p (Nat.lt_succ_self p) (fun j hj => h j (Nat.le_succ_of_le hj)) C hC hl

variable [Fintype J] {R : Space n → Output J → Prop}

theorem one_sheet (F : Strip n J) (h : ∀ p ≤ n, ¬ GeometryFault n w p)
    (hn : ¬ F.Moves) :
    ∃ M C : ℕ, ∀ N : ℕ, M ≤ N →
      Size (values (F.sheet F.middle) N w F.S) (C*N^cost n) := by
  have hnv : NoVariation F.S (F.sheet F.middle) := fun _ hsub hreg _ hx _ hy =>
    regular_constant (F.sheet_def F.inside) (F.horizontal _ F.inside)
      (R := fun x u => x ∈ F.S ∧ F.sheet F.middle x = u)
      (fun x h => ⟨h,rfl⟩) (fun ha => hn (.inl ha)) hreg hsub hx hy
  obtain ⟨M,C,hc⟩ := dimension_induction h hnv _ (singleton_family F.base) (fun X _ => ambient X)
  exact ⟨M,C,fun N he => hc _ he _ rfl (Subset.refl _)⟩

def sampled (R : Space n → Output J → Prop) (N w : ℕ) (u : Output J) :=
  ∃ x, boundedInteger N w x ∧ R x u

variable {k : ℕ} {F : Fin k → Strip n J}

theorem total_growth (hs : Covers R F) (h : ∀ p ≤ n, ¬ GeometryFault n w p)
    (hn : ∀ i, ¬(F i).Moves) :
    ∃ M C : ℕ, ∀ N : ℕ, M ≤ N → Size (sampled R N w) (C*N^cost n) := by
  classical
  choose M C he using fun i => one_sheet (F i) h (hn i)
  obtain ⟨m,hm⟩ := Finite.bddAbove_range M
  obtain ⟨c,hc⟩ := Finite.bddAbove_range C
  refine ⟨m,k*c,fun N hN => ?_⟩
  rw [mul_assoc,← Fintype.card_fin k]
  apply Size.cover (fun i : Fin k => values ((F i).sheet (F i).middle) N w (F i).S)
  · rintro u ⟨x,hx,hR⟩
    obtain ⟨i,hi,v,hv,rfl⟩ := (hs _ _).mp hR
    exact ⟨i,x,hi,hx,((F i).collapse (hn i) hi hv).symm⟩
  · exact fun i => (he i N ((hm (mem_range_self _)).trans hN)).mono
      (Nat.mul_le_mul_right _ (hc (mem_range_self _)))

theorem bounded_output {d : ℕ} (hs : Covers R F)
    (h : ∀ p ≤ n, ¬ GeometryFault n (heightExponent n d) p) (hn : ∀ i, ¬ (F i).Moves) :
    ¬Overflow R d := by
  obtain ⟨M,C,hg⟩ := total_growth hs h hn
  intro large
  let c := (C:ℝ)*((M:ℝ)+2)^budget n
  obtain ⟨T,ht,s,he,hgt⟩ := large (1+c) (le_add_of_nonneg_right (by unfold c; positivity))
  obtain ⟨N,hN,_,htN,hNt⟩ := choose_scale n M ht
  have hh := hg N hN s (fun u hu => at_scale ht htN (he u hu))
  apply hgt.not_ge
  calc
    _ ≤ C * (N:ℝ)^cost n := by exact_mod_cast hh
    _ ≤ C * (((M:ℝ)+2)^budget n * T) := mul_le_mul_of_nonneg_left hNt (Nat.cast_nonneg _)
    _ = c*T := by unfold c; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans ht)

theorem extraction_cases {d : ℕ} (hs : Covers R F) (h : Overflow R d) :
    (∃ i, (F i).Moves) ∨ ∃ p ≤ n, GeometryFault n (heightExponent n d) p := by
  by_contra! he
  exact bounded_output hs he.2 he.1 h

end EAC.ResultI.Count.HP
end
