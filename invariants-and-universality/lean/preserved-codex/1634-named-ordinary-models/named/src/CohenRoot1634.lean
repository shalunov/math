import GreedyInModel1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {N D X V r : ZFSet.{u}} (U : TransitiveZFC N) (inc : M ⊆ N)
    {Q : InternalForcing M} (w : IsCohen M X omega Q)

include B U inc in
theorem large_nonempty (vm : V ∈ N) (h : ¬ Below N V omega) : ∃ x, x ∈ V := by
  by_contra z
  obtain ⟨F,m,f⟩ := B.idBound B.nat
  exact h (restrict_small B U inc vm (inc B.nat) ⟨F,inc m,f⟩
    (fun x a => (z ⟨x,a⟩).elim))

include B U inc w in
theorem fixed_bound (dm : D ∈ N) (s : D ⊆ Q.carrier) (h : ¬ Below N D omega) :
    ∃ V ∈ N, V ⊆ D ∧ ¬ Below N V omega ∧
      ∃ k : ℕ, ∀ p ∈ V, (p : Set ZFSet.{u}).ncard ≤ k := by
  let H := relation omega Q.carrier (fun i p => Width M p i)
  have m : H ∈ M := B.rel B.nat Q.carrier_mem (by unfold Width Coding; internal_def)
  let A := fun i => ZFSet.sep (fun p => pair i p ∈ H) D
  have am (i) (j : i ∈ omega) : A i ∈ N := by
    have q := two (inc (B.transitive B.nat j)) (inc m)
    exact coded U.toSpace dm q (by space_def U.toSpace q)
  by_cases t : ∃ i ∈ omega, ¬ Below N (A i) omega
  · obtain ⟨i,j,e⟩ := t
    refine ⟨A i,am i j,fun _ a => (mem_sep.mp a).1,e,(i : Set ZFSet.{u}).ncard,?_⟩
    intro p a
    obtain ⟨_,l,u⟩ := rel_mem.mp (mem_sep.mp a).2
    exact B.width_bound (Q.down Q.carrier_mem l) j u
  apply False.elim
  apply h
  apply countable_rows B U inc dm (inc m)
  · intro p j
    obtain ⟨i,k,b⟩ := B.width (Q.down Q.carrier_mem (s j)) (w.finite ⟨p,s j⟩)
    exact ⟨i,k,rel_mem.mpr ⟨k,s j,b⟩⟩
  intro i j
  exact ⟨A i,am i j,Classical.byContradiction (fun n => t ⟨i,j,n⟩),
    fun _ a b => mem_sep.mpr ⟨a,b⟩⟩

def WithLiteral (V x : ZFSet.{u}) := ZFSet.sep (fun p => x ∈ p) V

/-- On an uncountable subfamily, the literals whose stars are uncountable
are precisely the finite common root. -/
def RootFamily (N D V r : ZFSet.{u}) :=
  V ∈ N ∧ V ⊆ D ∧ ¬ Below N V omega ∧ r ∈ N ∧
    (∀ p ∈ V, r ⊆ p) ∧ ∀ x ∈ N, x ∉ r → Below N (WithLiteral V x) omega

include B U inc w in
theorem finite_root (dm : D ∈ N) (s : D ⊆ Q.carrier) (h : ¬ Below N D omega) :
    ∃ V r, RootFamily N D V r := by
  obtain ⟨H,m,a,e,n,b⟩ := fixed_bound B U inc w dm s h
  have u := U.toSpace
  suffices aux : ∀ k : ℕ, ∀ V ∈ N, V ⊆ H → ¬ Below N V omega →
      ∀ r ∈ N, (∀ p ∈ V, r ⊆ p) → n ≤ (r : Set ZFSet.{u}).ncard + k →
      ∃ W t, RootFamily N D W t by
    exact aux n H m (fun _ i => i) e ∅ (u.down (inc B.nat) omega_zero)
      (fun _ _ _ i => (notMem_empty _ i).elim) (Nat.le_add_left _ _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V vm vh big r rm root z
    by_cases d : ∃ x ∈ N, x ∉ r ∧ ¬ Below N (WithLiteral V x) omega
    · obtain ⟨x,xm,xr,l⟩ := d
      have t := two xm vm
      have mm : WithLiteral V x ∈ N := coded u vm t (by space_def u t)
      obtain ⟨p,j⟩ := large_nonempty B U inc mm l
      obtain ⟨i,o⟩ := mem_sep.mp j
      have ph := vh i
      have fin := w.finite ⟨p,s (a ph)⟩
      have rf : (r : Set ZFSet.{u}).Finite := fin.subset (fun _ y => root p i y)
      have grow : ((insert x r : ZFSet.{u}) : Set ZFSet.{u}).ncard =
          (r : Set ZFSet.{u}).ncard + 1 := by
        rw [coe_insert,Set.ncard_insert_of_notMem xr rf]
      have rt : ∀ q ∈ WithLiteral V x, (insert x r : ZFSet.{u}) ⊆ q := by
        intro q j z i
        obtain ⟨v,l⟩ := mem_sep.mp j
        exact (mem_insert_iff.mp i).elim (fun e => e.symm ▸ l) (fun e => root q v e)
      have le := (Set.ncard_le_ncard (show ((insert x r : ZFSet.{u}) : Set ZFSet.{u}) ⊆
        (p : Set ZFSet.{u}) from fun _ e => rt p j e) fin).trans (b p ph)
      exact ih (k-1) (by omega) _ mm (fun _ y => vh (mem_sep.mp y).1) l
        _ (insert_in u xm rm) rt (by omega)
    exact ⟨V,r,vm,fun _ y => a (vh y),big,rm,root,fun x j o =>
      Classical.byContradiction (fun l => d ⟨x,j,o,l⟩)⟩

end IU1634.Internal
