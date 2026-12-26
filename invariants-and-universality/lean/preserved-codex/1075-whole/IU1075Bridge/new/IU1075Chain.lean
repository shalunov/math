import IU1075Multi

/-! Finite accumulation of row masks. Only the subgroup needs a cocycle.
Compare IU1077Chain and IU1077Rigidity, 25a08127b880ccd394e519f2bf9a79f6ecb13a41. -/
namespace IU1075.Rows
noncomputable section
open IU1077 Function MeasureTheory Measure Set Filter
open scoped Classical
variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]
  {i : D →* G} (C : Restricted i K)

theorem concat {a b r : Double G → Tape G} (h : Link C a b) (h' : Link C b r) :
    Link C a r := by
  obtain ⟨φ,m,hφ⟩ := h
  obtain ⟨ψ,n,hψ⟩ := h'
  refine ⟨fun p => φ p * ψ p,m.mul n,fun d => ?_⟩
  filter_upwards [hφ d,hψ d] with p hp hq
  rw [hp,hq]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem chain [Infinite D] (hi : Injective i) (hk : Kazhdan D) :
    Link C Prod.fst Prod.snd := by
  have : Infinite G := Infinite.of_injective i hi
  obtain ⟨S,ε,he,hk'⟩ := close_invariant hk (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := ((eventually_all_finset S).mpr
    (fun d _ => step_discrete (C.c d⁻¹) (fun k => (C.mc _) (measurableSet_singleton k))
      (ε^2/2) (by positivity))).exists
  obtain ⟨s,B,mB,hB,uB⟩ := fragments (G := G × ℕ) n
  let T (t : Finset (s → Bool)) := ⋃ v ∈ t, B v
  have mt (t : Finset (s → Bool)) : MeasurableSet (T t) :=
    MeasurableSet.biUnion t.countable_toSet (fun v _ => mB v)
  have build (t : Finset (s → Bool)) : Link C Prod.fst (blend (T t)) := by
    induction t using Finset.induction_on with
    | empty =>
      have e : T ∅ = ∅ := by simp [T]
      rw [e,blend_empty]
      exact ⟨fun _ => 1,measurable_const,fun _ => ae_of_all _ fun _ => by simp⟩
    | @insert v t _ ih =>
      apply concat C ih
      have small : Step n (blend (T t)) (blend (T (insert v t))) := by
        refine ⟨blend_mp (mt _),blend_mp (mt _),fun a => ?_⟩
        have eq : T (insert v t) = B v ∪ T t := by simp [T]
        rw [eq]
        exact le_trans (measureReal_mono (fun _ hh => Ne.symm hh))
          ((blend_step (T t) (B v) (mB v) a).trans (hB v))
      let W := system C (mt t) (mt (insert v t))
      let v₀ := start (G × ℕ) K
      have close (d : D) (hd : d ∈ S) : ‖W.koopman d v₀ - v₀‖ < ε := by
        have h1 := hn d hd _ _ small
        have h2 := cost C (mt t) (mt (insert v t)) d
        change ‖W.koopman d v₀ - v₀‖^2 ≤ _ at h2
        nlinarith
      obtain ⟨w,hw,hfix⟩ := hk' _ W.koopman v₀ close
      exact graph_link C hi (mt _) (mt _) w hw hfix
  have hu : T Finset.univ = univ := by simpa [T] using uB
  have j := build Finset.univ
  rwa [hu,blend_all] at j

end
end IU1075.Rows
