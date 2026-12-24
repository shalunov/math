module
public import ModulusRecordedCurryExact
public import ModularTruncationCoherenceExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code LevelDivision
open Function Set MeasureTheory Coordinates LevelDivision LevelDivision.Code SuccessiveRoots
noncomputable section

theorem killed_linear_form_congr {I : Type*} [Fintype I] [LinearOrder I]
    {A : I → Type*} [∀ i, AddCommGroup (A i)] {D : Type*} [AddCommGroup D]
    (f : MultilinearMap ℤ A D) (m : ℕ) (h : ∀ x, m • f x = 0)
    {x y : ∀ i, A i} (e : ∀ i, ∃ z, x i - y i = m • z) : f x = f y := by
  let q (i : I) := (quotientMod (A i) m).toIntLinearMap
  apply eq_on_linear_fibers f q
  · intro u i hu
    have hq : quotientMod (A i) m (u i) = quotientMod (A i) m 0 := by
      rw [map_zero]
      exact hu
    obtain ⟨a,ha⟩ := quotientMod_eq_iff.mp hq
    have ea : m • a = u i := by simpa only [sub_zero] using ha
    let w := update u i a
    have hw : update w i ((m : ℤ) • a) = u := by
      rw [natCast_zsmul,ea,update_idem,update_eq_self]
    conv_lhs => rw [← hw]
    rw [f.map_update_smul,natCast_zsmul,h]
  · intro i
    obtain ⟨z,hz⟩ := e i
    exact quotientMod_eq_iff.mpr ⟨z,hz.symm⟩

theorem one_anchor_completion {S : Type} [AddCommGroup S] [MeasurableSpace S]
    {s : ℕ} {D : Type} [AddCommGroup D] [MeasurableSpace D]
    (f : S →ₗ[ℤ] MultilinearMap ℤ (fun _ : Fin s => CantorLex →₀ ℤ) D)
    (hf : Measurable (fun q : S × (Fin s → (CantorLex →₀ ℤ)) => f q.1 q.2))
    (order : S → ℕ) (ho : Measurable order)
    (hpos : ∀ t, 0 < order t) (hkill : ∀ t, order t • t = 0) :
    ∃ G : S →ₗ[ℤ] MultilinearMap ℤ (fun _ : Fin s => FactorialCompletion CantorLex) D,
      Measurable (fun q : S × (Fin s → FactorialCompletion CantorLex) => G q.1 q.2) ∧
      ∀ t m (hm : 0 < m), m • t = 0 → ∀ y,
        G t y = f t (fun i => freeTruncation m hm (y i)) := by
  let A := Fin s → FactorialCompletion CantorLex
  let ev (m : ℕ) (hm : 0 < m) (t : S) (x : A) :=
    f t (fun i => freeTruncation m hm (x i))
  let G (t : S) (x : A) := ev (order t) (hpos t) t x
  have killed (t : S) (m : ℕ) (ht : m • t = 0) (x) : m • f t x = 0 := by
    have hh := DFunLike.congr_fun (map_nsmul f m t) x
    change f (m • t) x = m • f t x at hh
    rw [ht,map_zero,zero_apply] at hh
    exact hh.symm
  have refines (t : S) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (ht : m • t = 0) (hd : m ∣ n) (x : A) : ev m hm t x = ev n hn t x :=
    killed_linear_form_congr (f t) m (killed t m ht) (fun i =>
      freeTruncation_refines hm hn hd (x i))
  have eval (t : S) (m : ℕ) (hm : 0 < m) (ht : m • t = 0) (x : A) : G t x = ev m hm t x :=
    (refines t _ _ (hpos t) (Nat.mul_pos (hpos t) hm) (hkill t) (dvd_mul_right _ _) x).trans
      (refines t _ _ hm (Nat.mul_pos (hpos t) hm) ht (dvd_mul_left _ _) x).symm
  have hadd (t : S) (x : A) (i : Fin s) (a b : FactorialCompletion CantorLex) :
      G t (update x i (a+b)) = G t (update x i a) + G t (update x i b) := by
    let m := order t
    have hm := hpos t
    let v (j : Fin s) := freeTruncation m hm (x j)
    have hU (a : FactorialCompletion CantorLex) :
        G t (update x i a) = f t (update v i (freeTruncation m hm a)) := by
      apply congrArg (f t)
      funext j
      by_cases hj : j=i
      · subst j; simp [m]
      · simp [v,m,update_of_ne hj]
    rw [hU,hU,hU,← (f t).map_update_add]
    apply killed_linear_form_congr (f t) m (killed t m (hkill t))
    intro j
    by_cases hj : j=i
    · subst j
      simp only [update_self]
      exact freeTruncation_add m hm a b
    · exact ⟨0,by simp [update_of_ne hj]⟩
  let F (t : S) : MultilinearMap ℤ (fun _ : Fin s => FactorialCompletion CantorLex) D :=
    MultilinearMap.mk' (G t) (hadd t) (fun x i c a =>
      let u : FactorialCompletion CantorLex →+ D := AddMonoidHom.mk'
        (fun y => G t (update x i y)) (hadd t x i)
      map_zsmul u c a)
  have hF (t u : S) : F (t+u) = F t + F u := by
    apply MultilinearMap.ext
    intro x
    change G (t+u) x = G t x + G u x
    let m := order t * order u
    have hm : 0 < m := Nat.mul_pos (hpos t) (hpos u)
    have ht : m • t = 0 := by
      change (order t * order u) • t = 0
      rw [mul_comm,mul_smul,hkill,nsmul_zero]
    have hu : m • u = 0 := by
      change (order t * order u) • u = 0
      rw [mul_smul,hkill,nsmul_zero]
    have htu : m • (t+u) = 0 := by rw [smul_add,ht,hu,add_zero]
    rw [eval _ m hm htu,eval _ m hm ht,eval _ m hm hu]
    exact DFunLike.congr_fun (map_add f t u) _
  let K := (AddMonoidHom.mk' F hF).toIntLinearMap
  refine ⟨K,?_,eval⟩
  let c (q : S×A) := order q.1
  have hc : Measurable c := ho.comp measurable_fst
  let g (m : ℕ) (q : S×A) := if hm : 0 < m then ev m hm q.1 q.2 else 0
  have hg (m : ℕ) : Measurable (g m) := by
    by_cases hm : 0 < m
    · simp only [g,dite_eq_left hm]
      exact hf.comp (measurable_fst.prodMk (Measurable.of_eval (fun i =>
        (freeTruncation_measurable cantorLex_measurable_lt m hm).comp
          ((measurable_pi_apply i).comp measurable_snd))))
    · simp only [g,dite_eq_right hm]
      exact measurable_const
  have e (q : S×A) : g (c q) q = K q.1 q.2 := by
    change g (c q) q = G q.1 q.2
    simp [g,c,hpos,G]
  simpa only [e] using (measurable_countable_cases c hc g hg)

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.one_anchor_completion
