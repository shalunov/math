import SharpActualEMRealizationTest
import SharpActualEMPolarStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 31000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i u d W Q D F T : V.obj}
  {H : V.obj → Prop}

/-- A prefix bound chosen before the word points suffices simultaneously
for all of them. For a failure on an ordinal trial the original selector
must return to the earlier level whenever the body is universal. -/
theorem SharpEMRealizationTest.ordinal_return (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (dc : V.mem d G.C) :
    ∃ n, V.mem n V.omega ∧ ∀ i K O C E S W Q D F T a y, V.mem i Y →
      sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A v W Q D F T →
      V.Map a V.omega K → sharpEMFixedPart V A γ a n → sharpEMLeastFailure V W Q T d a y →
      (∃ z, V.mem z v ∧ ¬ sharpEMInst V W T d a z) →
      V.mem y K ∨ (¬ sharpEMUniversal G d ∧
        (∃ u U, V.mem u v ∧ sharpEMRealizingLevel V A γ σ σ L L i u U) ∧
        ∀ u U R N B P, V.mem u v → sharpEMRealizingLevel V A γ σ σ L L i u U →
          sharpEMCutFrame V A u U R N B P →
          ∃ x, V.mem γ x ∧ V.mem x i ∧ ¬ sharpEMInst V U P d a x ∧ sharpEMInst V W T d a x) := by
  obtain ⟨n,nw,desc⟩ := sharp_actual_em_ordinal_descent G dc
  obtain ⟨j,t,X,vj,_,ht,high⟩ := q.high
  obtain ⟨Z,B',Y',J,r⟩ := high.cut
  have vt := r.1.1.1 _ high.height.2.1 _ vj
  refine ⟨n,nw,?_⟩
  intro i K O C E S W Q D F T a y iy f h am fixed fail ord
  by_cases yk : V.mem y K
  · exact .inl yk
  have cl := sharp_actual_em_adherent_return G q.facts.bound q.facts.mark q.tail
    (.inl q.hv) (.inr ht) h r vt
  have localize (u U R N B P) (uv : V.mem u v)
      (low : sharpEMRealizingLevel V A γ σ σ L L i u U)
      (g : sharpEMCutFrame V A u U R N B P) :=
    desc A γ σ σ L L i u v j t K O C E S U R N B P W Q D F T X Z B' Y' J a y q.facts.mark
      low high uv vj f g h r cl am fixed fail yk ord
  obtain ⟨_,_,uv,low⟩ := q.realizes _ iy
  obtain ⟨_,_,_,_,g⟩ := low.cut
  exact .inr ⟨(localize _ _ _ _ _ _ uv low g).1,q.realizes _ iy,
    fun _ _ _ _ _ _ e l c => (localize _ _ _ _ _ _ e l c).2⟩

/-- Positive bodies include arbitrarily nested universal quantifiers.
No condition on the kind of object chosen by the selector is needed. -/
theorem SharpEMRealizationTest.positive_return (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (dc : V.mem d G.C) (pos : sharpEMUniversal G d) :
    ∃ n, V.mem n V.omega ∧ ∀ i K O C E S W Q D F T a y, V.mem i Y →
      sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A v W Q D F T →
      V.Map a V.omega K → sharpEMFixedPart V A γ a n → sharpEMLeastFailure V W Q T d a y →
      (V.Ordinal y ∨ ∃ z, V.mem z v ∧ ¬ sharpEMInst V W T d a z) → V.mem y K := by
  obtain ⟨n,nw,ret⟩ := q.ordinal_return G dc
  refine ⟨n,nw,?_⟩
  intro i K O C E S W Q D F T a y iy f h am fixed fail ord
  have trial : ∃ z, V.mem z v ∧ ¬ sharpEMInst V W T d a z := by
    rcases ord with oy|bad
    · have seg := (sharp_actual_em_history_mark q.facts.mark h.1.1
        (q.tail.ord _ q.hv).2 (sharp_actual_em_order_last h.1.2)).2.2.2
      exact ⟨y,(seg _ oy).mp fail.1,fail.2.1⟩
    exact bad
  exact (ret _ _ _ _ _ _ _ _ _ _ _ _ _ iy f h am fixed fail trial).resolve_right
    (fun no => no.1 pos)

end IU13B2.Dyadic.InternalTree.Loom
