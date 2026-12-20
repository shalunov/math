module
public import SKCanonical

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
open Matrix
theorem verify_history (w : Word S) : ∀ t ∈ historiesOf w, verifiedTerm S w.order t := by
  induction w with
  | base A h =>
    intro t m
    simp only [historiesOf,List.mem_singleton] at m
    subst t;exact ⟨rfl,norm_one,by change rooted S [];rw [rooted];trivial,h⟩
  | mul a b u v =>
    intro t m
    obtain ⟨x,hx,p⟩ := List.mem_flatMap.mp m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp p
    exact verify_merge (u _ hx) (v _ hy)
  | adj a u =>
    intro t m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,q,r,s⟩ := u _ hx
    exact ⟨p,by simpa [adjTerm] using q,r,support_star s⟩
  | ad a u =>
    intro t m
    obtain ⟨x,hx,p⟩ := List.mem_flatMap.mp m
    exact verify_children (u _ hx) p

theorem children_value (Γ : ℝ) (J : Bonds n) {k : ℕ} {t : HistoryTerm n}
    (h : verifiedTerm S k t) :
    positions (children S t) (termValue Γ J) = delta Γ J (termValue Γ J t) := by
  rw [pos_children,termValue,term_delta Γ J _ _ S _ h.2.2.2]
  simp only [positions,edgeKids,siteKids,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,termValue]

theorem delta_sum (Γ : ℝ) (J : Bonds n) (ts : List (HistoryTerm n)) :
    positions ts (fun t => delta Γ J (termValue Γ J t)) =
    delta Γ J (positions ts (termValue Γ J)) := by
  induction ts with
  | nil => simp [positions,delta]
  | cons t ts ih => rw [pos_cons,pos_cons,ih];simp only [delta,mul_add,add_mul];abel

theorem realize (Γ : ℝ) (J : Bonds n) (w : Word S) :
    positions (historiesOf w) (termValue Γ J) = w.eval Γ J := by
  induction w with
  | base A h => simp [historiesOf,Word.eval,positions,termValue,pauliTerm,bare,monom]
  | mul a b u v =>
    rw [historiesOf,Word.eval,pos_cross]
    simp only [term_product,pos_left,pos_right,u,v]
  | adj a u =>
    rw [historiesOf,Word.eval,pos_map,← u]
    simp only [term_adj]
    generalize historiesOf a = ts
    induction ts with
    | nil => simp [positions]
    | cons t ts ih => rw [pos_cons,pos_cons,star_add,ih]
  | ad a u =>
    rw [historiesOf,Word.eval,pos_flat,← u,← delta_sum]
    exact pos_eq fun t m => children_value Γ J (verify_history a t m)

def averaged (Γ β : ℝ) (F : Bonds n → Mat (Cube n)) :=
  ∫ J, expectation Γ β F J ∂bondLaw n

theorem list_mean {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) {k : ℕ}
    (ts : List (HistoryTerm n)) (h : ∀ t ∈ ts, verifiedTerm S k t) :
    Integrable (expectation Γ β (fun J => positions ts (termValue Γ J))) (bondLaw n) ∧
    averaged Γ β (fun J => positions ts (termValue Γ J)) = positions ts (termMean Γ β) := by
  induction ts with
  | nil => unfold averaged expectation;simp [positions]
  | cons t ts ih =>
    obtain ⟨hf,hv⟩ := ih fun x m => h _ (List.mem_cons_of_mem _ m)
    have m := support_string (h _ List.mem_cons_self).2.2.2
    have u : expectation Γ β (fun J => positions (t::ts) (termValue Γ J)) =
        fun J => bare n Γ t.transverse t.edges.length t.phase *
        (monom J t.edges * mixed [] (skTrace Γ β t.op) J) +
          expectation Γ β (fun P => positions ts (termValue Γ P)) J := by
      funext J
      simp only [expectation,pos_cons,mul_add,trace_add,termValue,pauliTerm,
        Matrix.mul_smul,trace_smul,smul_eq_mul,mul_assoc,mixed,skTrace]
    rw [averaged,u,pos_cons]
    have hi := (product_int hg hb m t.edges []).const_mul (bare n Γ t.transverse t.edges.length t.phase)
    refine ⟨hi.add hf,?_⟩
    rw [integral_add hi hf,integral_const_mul,mixed,gaussian_pairings hg hb m]
    exact congrArg (_ + ·) hv

-- REPORTS
end SK
end
end
#check SK.verify_history
#print axioms SK.verify_history
#check SK.children_value
#print axioms SK.children_value
#check SK.delta_sum
#print axioms SK.delta_sum
#check SK.realize
#print axioms SK.realize
#check SK.list_mean
#print axioms SK.list_mean
