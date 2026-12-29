import RR.MeshProgram
open MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open Set RR.Mass RR.Laws
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum RR.Cube
open scoped Classical
namespace RR.Fetch
noncomputable section

theorem below {u : ℝ} (N : ℕ) (t : u ≤ N) :
    ∃ j ≤ N, (j = 0 ∨ (j:ℝ) < u) ∧ u ≤ j + (1:ℝ) := by
  induction N with
  | zero => exact ⟨0,le_rfl,.inl rfl,by linarith⟩
  | succ n ih =>
    by_cases l : (n:ℝ) < u
    · exact ⟨n,n.le_succ,.inr l,by simpa using t⟩
    obtain ⟨j,x,y,z⟩ := ih (le_of_not_gt l)
    exact ⟨j,x.trans n.le_succ,y,z⟩

theorem chosen {P : Record → ℕ → Prop} (h : Test P) :
    ∃ e, Num e ∧ ∀ {b : Tape} {ν : ℕ → Law} {a z : Point} {μ : ℕ → Law},
      Prepared b (fun _ => True) ν a z μ →
      ∀ (K N v k : ℕ), k ≤ K → 0 < N → ∃ d,
        patch d ⊆ event P (cuts a) k ∧
        fairHaar.real (event P (cuts a) k \ patch d) ≤ 1/N ∧
        (ν d : Measure Point).real (ball z (sizes μ z (headroom e K N) v)) < budget v := by
  obtain ⟨e,t,w⟩ := mesh_program h
  refine ⟨e,t,?_⟩
  intro b ν a z μ p K N v k hk hN
  have y : fairHaar.real (event P (cuts a) k) ≤ 1 := by
    simp
  obtain ⟨j,l,u,g⟩ := below N
    (mul_le_of_le_one_right (Nat.cast_nonneg _) y)
  obtain ⟨c,f⟩ := w a k N j u
  obtain ⟨r,s,d,q,t⟩ := p.small_answer _ v _ (covers e hk l) c
  obtain ⟨i,m⟩ := f r s d q
  refine ⟨d,i,?_,t⟩
  rw [measureReal_sdiff i (clopen _).1.measurableSet,le_div_iff₀ (by positivity)]
  linarith

theorem radii_read {e K N v : ℕ → ℕ} (he : Num e) (hK : Num K) (hN : Num N) (hv : Num v)
    {b : Tape} {ν : ℕ → Law} {a z : Point} {μ : ℕ → Law}
    (p : Prepared b (fun _ => True) ν a z μ) :
    Reduces (realCuts (fun i => sizes μ z (headroom e (K i) (N i)) (v i))) (cuts z) := by
  apply Reduces.trans _ p.radii
  refine ⟨_,test_mem (fun O => .pair (.pair (((headroom_num he hK hN) O).comp .left)
    ((hv O).comp .left)) .id),?_⟩
  ext k
  simp only [sizeCuts,realCuts,ii,Set.mem_ofPred_eq,Nat.unpair_pair,Function.comp_apply]

end
end RR.Fetch
