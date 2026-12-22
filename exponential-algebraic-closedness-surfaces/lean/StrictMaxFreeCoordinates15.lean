module
public import StrictRationalEnvelope14
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace EAC.ResultI.StrictCone
variable {n r : ℕ} {K : Type} [Field K] [CharZero K]

/-- Select an integer-independent coordinate subtuple that cannot be
enlarged by any further original coordinate. -/
theorem maximal_free_coordinates (g : Fin n → K) (hn : g≠0) :
    ∃ r, 0<r ∧ r≤n ∧ ∃ b : Fin r ↪ Fin n, LinearIndependent ℤ (g ∘ b) ∧
      ∀ t:Fin n,t ∉ range b → ¬ LinearIndependent ℤ (Fin.cons (g t) (g ∘ b)) := by
  classical
  obtain ⟨t,ht⟩ : ∃ t,g t≠0 := by by_contra! h; exact hn (funext h)
  let P (s:ℕ) := ∃ b : Fin s ↪ Fin n, LinearIndependent ℤ (g ∘ b)
  have lone : P 1 := ⟨⟨fun _=>t,fun _ _ _=>Subsingleton.elim _ _⟩,linearIndependent_unique_iff.mpr ht⟩
  have one : 1≤n := by have := t.isLt; omega
  let r := Nat.findGreatest P n
  obtain ⟨b,li⟩ := Nat.findGreatest_spec one lone
  refine ⟨r,Nat.le_findGreatest one lone,Nat.findGreatest_le _,b,li,?_⟩
  intro u un ind
  let v : Fin (r+1) → Fin n := Fin.cons u b
  have vi : Function.Injective v := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (un ⟨_,h.symm⟩).elim
    · exact (un ⟨_,h⟩).elim
    · exact congrArg Fin.succ (b.injective h)
  have eq : g ∘ v = Fin.cons (g u) (g ∘ b) := funext fun i => by cases i using Fin.cases <;> rfl
  have pr : P (r+1) := ⟨⟨v,vi⟩,(by change LinearIndependent ℤ (g ∘ v); rw [eq]; exact ind)⟩
  have le := Fintype.card_le_of_injective v vi
  simp only [Fintype.card_fin] at le
  exact (Nat.not_succ_le_self r) (Nat.le_findGreatest le pr)

/-- Dependence on adding t gives an honest integral relation whose
coefficient at t is nonzero (no rational denominators are needed). -/
theorem dependence_pivot (h : Fin r → K) (li : LinearIndependent ℤ h) (t : K)
    (dep : ¬ LinearIndependent ℤ (Fin.cons t h)) :
    ∃ a : ℤ,a≠0 ∧ ∃ v : Fin r → ℤ, (a:K)*t + ∑ j,(v j:K)*h j=0 := by
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨v,zero,j,ne⟩ := dep
  rw [Fin.sum_univ_succ] at zero
  simp only [Fin.cons_zero,Fin.cons_succ] at zero
  refine ⟨v 0,?_,fun i=>v i.succ,by simpa only [zsmul_eq_mul] using zero⟩
  intro hz
  rw [hz,zero_smul,zero_add] at zero
  have all := Fintype.linearIndependent_iff.mp li (fun i=>v i.succ) zero
  cases j using Fin.cases with
  | zero => exact ne hz
  | succ i => exact ne (all i)

end EAC.ResultI.StrictCone
end
