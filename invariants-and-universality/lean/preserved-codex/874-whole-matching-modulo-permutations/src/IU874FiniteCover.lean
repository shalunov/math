import IU222Cap
open IU16410 IU823FO
open IU222FO (FiniteIn CountableIn)
open Classical
namespace IU874Finite
universe u
variable {M : Model.{u}} {I J H B W : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

/-- Finite choice for a cover by an internal relation. The induction is in M.
    A sequence of length n is enough even when the enumeration of H repeats. -/
theorem finite_subcover (fin : FiniteIn M H)
    (cov : ∀ h, M.mem h H → ∃ z, M.mem z B ∧ M.atPair W z h) :
    ∃ F, IU222FO.Head M B F ∧ ∀ h, M.mem h H → ∃ z, M.mem z F ∧ M.atPair W z h := by
  obtain ⟨n,t,ht⟩ := fin
  let P (m : N M) := m ≤ n → ∃ s, ∀ i : N M, i < m →
    M.mem (read M s i.v) B ∧ M.atPair W (read M s i.v) (read M t i.v)
  have dp : D (base M) (fun x => P (asN M x)) := by
    unfold P Sets.atPair
    fo
  have start : P 0 := fun _ => ⟨M.empty,fun i l => (lt0 i l).elim⟩
  have step (m : N M) (ih : P m) : P (S m) := by
    intro hm
    have mn := Sle.mp hm
    obtain ⟨s,k⟩ := ih (le_of_lt mn)
    obtain ⟨z,hz,w⟩ := cov _ ((ht _).mpr ⟨m,mn,rfl⟩)
    obtain ⟨s',e⟩ := seq_exists M (f:=fun i => if i = m then z else read M s i.v)
      (by apply V.ite <;> fo)
    refine ⟨s',fun i hi => ?_⟩
    rw [e i]
    rcases ltS.mp hi with rfl|l
    · rw [ite_eq_left rfl]
      exact ⟨hz,w⟩
    · rw [ite_eq_right (show i ≠ m from fun q => ir i (q.symm ▸ l))]
      exact k i l
  obtain ⟨s,hs⟩ := D.ind (r:=P) dp start step n (IU823FO.refl n)
  obtain ⟨F,hF⟩ := sep B (p:=fun z => ∃ i : N M, i < n ∧ read M s i.v = z) (by fo)
  have range (z) : M.mem z F ↔ ∃ i : N M, i < n ∧ read M s i.v = z := by
    rw [hF]
    exact ⟨And.right,fun ⟨i,l,e⟩ => ⟨e ▸ (hs i l).1,i,l,e⟩⟩
  refine ⟨F,⟨fun z h => ((hF z).mp h).1,n,s,range⟩,?_⟩
  intro h m
  obtain ⟨i,l,rfl⟩ := (ht h).mp m
  exact ⟨_,(range _).mpr ⟨i,l,rfl⟩,(hs i l).2⟩

/-- Every fiber of an internal map with domain contained in a finite list is
    an actual finite set in the model. The empty fiber is allowed. -/
theorem finite_fiber (fin : FiniteIn M I) {U : M.obj} (sub : M.sub U I) (δ j : M.obj) :
    ∃ F, FiniteIn M F ∧ ∀ i, M.mem i F ↔ M.mem i U ∧ read M δ i = j := by
  obtain ⟨F,h⟩ := sep U (p:=fun i => read M δ i = j) (by fo)
  exact ⟨F,IU222FO.fin_sub fin (fun i m => sub i ((h i).mp m).1),h⟩
end IU874Finite
