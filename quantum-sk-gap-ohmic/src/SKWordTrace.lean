module
public import SKWords

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
structure HistoryTerm (n : ℕ) where
  transverse : ℕ
  phase : ℂ
  edges : List (Pair n)
  op : Mat (Cube n)

def verifiedTerm (S : Finset (Fin n)) (k : ℕ) (t : HistoryTerm n) :=
  t.transverse + t.edges.length = k ∧ ‖t.phase‖ = 1 ∧ rooted S t.edges ∧
    Supported (reached S t.edges) t.op

def termValue (Γ : ℝ) (J : Bonds n) (t : HistoryTerm n) :=
  pauliTerm Γ t.transverse t.phase t.edges t.op J

def termMean (Γ β : ℝ) (t : HistoryTerm n) :=
  bare n Γ t.transverse t.edges.length t.phase *
    pairingSum t.edges (fun ss => ∫ J, mixed ss (skTrace Γ β t.op) J ∂bondLaw n)

def expectation (Γ β : ℝ) (F : Bonds n → Mat (Cube n)) (J : Bonds n) :=
  trace (rho (potential J) Γ β * F J)

theorem expected_expansion {S : Finset (Fin n)} {Γ β : ℝ} {k : ℕ}
    {F : Bonds n → Mat (Cube n)} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (h : Expanded S Γ k F) :
    Integrable (expectation Γ β F) (bondLaw n) ∧
    ∃ ts : List (HistoryTerm n), (∀ t ∈ ts, verifiedTerm S k t) ∧
      (∀ J, F J = (ts.map (termValue Γ J)).sum) ∧
      (∫ J, expectation Γ β F J ∂bondLaw n) = (ts.map (termMean Γ β)).sum := by
  induction h with
  | zero =>
    refine ⟨?_,[],?_⟩
    · unfold expectation;simp
    · simp [expectation]
  | @add F G _ _ a b =>
    obtain ⟨af,x,hx,qx,ex⟩ := a
    obtain ⟨ag,y,hy,qy,ey⟩ := b
    have q : expectation Γ β (fun J => F J + G J) =
        fun J => expectation Γ β F J + expectation Γ β G J := by
      funext J;simp only [expectation,mul_add,trace_add]
    rw [q]
    refine ⟨af.add ag,x++y,?_,?_,?_⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (hx t) (hy t)
    · intro J;change F J + G J = _;rw [qx,qy,List.map_append,List.sum_append]
    · rw [integral_add af ag,ex,ey,List.map_append,List.sum_append]
  | @term u z ps A a b c d =>
    have m := support_string d
    have q : expectation Γ β (pauliTerm Γ u z ps A) = fun J =>
        bare n Γ u ps.length z * (monom J ps * mixed [] (skTrace Γ β A) J) := by
      funext J;rw [expectation,pauliTerm,Matrix.mul_smul,trace_smul,smul_eq_mul,
        mul_assoc,mixed,skTrace]
    rw [q]
    refine ⟨(product_int hg hb m ps []).const_mul _,[⟨u,z,ps,A⟩],?_,?_,?_⟩
    · simpa only [List.forall_mem_singleton] using! (show verifiedTerm S k ⟨u,z,ps,A⟩
        from ⟨a,b,c,d⟩)
    · intro J;simp [termValue]
    · rw [integral_const_mul,mixed,gaussian_pairings hg hb m]
      simp [termMean]

theorem microscopic_word {S : Finset (Fin n)} {Γ β : ℝ}
    (hg : 0 ≤ Γ) (hb : 0 ≤ β) (w : Word S) :
    Integrable (fun J => trace (rho (potential J) Γ β * w.eval Γ J)) (bondLaw n) ∧
    ∃ ts : List (HistoryTerm n), (∀ t ∈ ts, verifiedTerm S w.order t) ∧
      (∀ J, w.eval Γ J = (ts.map (termValue Γ J)).sum) ∧
      (∫ J, trace (rho (potential J) Γ β * w.eval Γ J) ∂bondLaw n) =
        (ts.map (termMean Γ β)).sum :=
  expected_expansion hg hb (expand_word Γ w)

-- REPORTS
end SK
end
end
#check SK.expected_expansion
#print axioms SK.expected_expansion
#check SK.microscopic_word
#print axioms SK.microscopic_word
