import RR.Completeness
import RR.Separation
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set RR.Transport RR.Enum
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical
namespace RR.Separation
noncomputable section

def rowProgram (u : ℕ) :=
  ∃ a t, Valid (Nat.testBit 0) t ∧ row t u.unpair.1 u.unpair.2 a

theorem rowProgram_semi (O : Set (ℕ →. ℕ)) : Semi O rowProgram := by
  unfold rowProgram
  apply semi_ex
  apply semi_ex
  exact semi_check ((valid_mask (.const 0) .right).and
    (check_row .right (projL (projL .left)) (projR (projL .left)) (projR .left)))

def universal (X : Record) (p : ℕ) :=
  ∃ d, rowProgram (Nat.pair p.unpair.1 (Nat.pair d p.unpair.2)) ∧ mask d ⊆ X

theorem universal_test : Test universal := by
  unfold universal
  simp only [Set.subset_def]
  apply test_ex
  apply Test.and ((Test.uniform rowProgram_semi).sub fun _ =>
    .pair (projL .left) (.pair .right (projR .left)))
  apply Test.small _ (fun _ => .right)
  exact test_mem fun _ => .right

theorem universal_index {P : Record → ℕ → Prop} (h : Test P) :
    ∃ e : ℕ, ∀ X i, universal X (Nat.pair e i) ↔ P X i := by
  obtain ⟨T,u,g⟩ := (listed_iff _).mpr h
  let t := fun k => decide (T k)
  have a : Semi (tapeOracle (Nat.testBit 0)) (fun i => t i = true) :=
    (u _).congr (by simp [t])
  obtain ⟨e,v⟩ := (Prediction.semi_iff _ _).mp a
  refine ⟨tag (exprAt e),fun X i => ?_⟩
  change universal X (Nat.pair (tag (exprAt e)) i) ↔ i ∈ {j | P X j}
  rw [g]
  have b (p : ℕ) : rowProgram (Nat.pair (tag (exprAt e)) p) ↔ T p := by
    have w := W_spec e (Nat.testBit 0) p
    simp only [← records_exact,records,v,t,decide_eq_true_eq] at w
    simpa only [rowProgram,Nat.unpair_pair] using w.symm
  simp only [universal,Nat.unpair_pair,b]

/-- Uniform diagonal substitution in a whole family of positive tests. -/
theorem diagonal (R : (Record → ℕ → Prop) → Prop)
    (step : ∀ U, Test U → ∃ F, Test F ∧ ∀ e : ℕ,
      (∀ X j, U X (Nat.pair e j) ↔ F X (Nat.pair e j)) →
        R (fun X j => U X (Nat.pair e j))) :
    ∃ U, Test U ∧ R U := by
  let D (X : Record) (p : ℕ) := universal X (Nat.pair p.unpair.1 p)
  have d : Test D := universal_test.sub fun _ => .pair .left .id
  obtain ⟨F,b,l⟩ := step D d
  obtain ⟨e,t⟩ := universal_index b
  exact ⟨_,d.sub (fun _ => .pair (.const e) .id),l e
    (by intro X j; simp only [D,Nat.unpair_pair,t])⟩
theorem insert_at {Θ Ψ : Record → Record} (ht : Operator Θ) (hp : Operator Ψ)
    {P N : Record → ℕ → Prop} (p : Test P) (n : Test N) :
    ∃ L R, Test L ∧ Test R ∧ ∀ X, Good Θ Ψ X → ∀ k, P X k ∨ N X k →
      (¬N X k → L X k) ∧ (L X k → ¬R X k) ∧ (¬R X k → P X k) := by
  obtain ⟨U,V,u,v,a⟩ := separate ht hp p
  obtain ⟨W,Z,w,z,b⟩ := separate ht hp n
  refine ⟨side U Z 0,side W V 1,side_test u z _,side_test w v _,fun X h k cover => ?_⟩
  obtain ⟨eq,ne,no⟩ := a X h k
  obtain ⟨eq',ne',no'⟩ := b X h k
  refine ⟨?_,?_,?_⟩
  · intro c
    have f := cover.resolve_right c
    obtain ⟨i,d⟩ := eq.mp f
    exact ⟨i,d,fun j _ => no' c j⟩
  · rintro ⟨i,s,q⟩ ⟨j,t,r⟩
    rcases lt_or_ge j i with l|l
    · exact ne' j t (q j l)
    exact ne i s (r i (by omega))
  intro t
  by_contra g
  have d := eq'.mp (cover.resolve_left g)
  obtain ⟨j,q⟩ := d
  exact t ⟨j,q,fun i _ => no g i⟩

end
end RR.Separation
