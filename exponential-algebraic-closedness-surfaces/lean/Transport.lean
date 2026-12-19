module
public import Locus
public import Shift
public import Mathlib.FieldTheory.AlgebraicClosure
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI
variable {n k d : ℕ} {V : Set (Point n)} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem q_zero (hq : Generic V q) {f g : Point n → ℂ} (he : ∀ p ∈ V, f p = g p) :
    q f = q g := by
  have h := hq.1 (f-g) (fun p hp => sub_eq_zero.mpr (he p hp))
  rwa [map_sub,sub_eq_zero] at h

theorem q_project (hc : ClosedG V) (hq : Generic V q) (A : Rows k n)
    {f : (Coord k → ℂ) → ℂ} (hf : Poly f)
    (h : q (fun p => f (coords (pairMap A p))) = 0) :
    ∀ p ∈ V, f (coords (pairMap A p)) = 0 := by
  obtain ⟨g,d,hg,hd,ha⟩ := clear_pair A hf
  have eq := q_zero hq (f := (fun p => f (coords (pairMap A p))) * (fun p => d (coords p)))
    (g := fun p => g (coords p)) (fun p hp => (ha p (hc.1 p hp)).2)
  rw [map_mul,h,zero_mul] at eq
  intro p hp
  exact (mul_eq_zero.mp (((ha p (hc.1 p hp)).2).trans (hq.2 g hg eq.symm p hp))).resolve_right
    (ha p (hc.1 p hp)).1


theorem single_independence [IsAlgClosed K] (hc : ClosedG V) (hq : Generic V q)
    (A : Rows k n) (i : Coord k)
    (h : ∀ c : ℂ, ∃ p ∈ V, coords (pairMap A p) i ≠ c) :
    AlgebraicIndependent ℂ (fun _ : Fin 1 => q (fun p => coords (pairMap A p) i)) := by
  rw [algebraicIndependent_unique_type_iff]
  intro ha
  have hm := mem_algebraicClosure_iff.mpr ha
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff ℂ K).mpr inferInstance] at hm
  obtain ⟨c,hc'⟩ := IntermediateField.mem_bot.mp hm
  obtain ⟨p,hp,hp'⟩ := h c
  apply hp'
  apply sub_eq_zero.mp
  apply q_project hc hq A ((Poly.x i).sub (Poly.c c)) _ p hp
  exact (map_sub q (fun p => coords (pairMap A p) i) (algebraMap ℂ (Point n → ℂ) c)).trans
    (sub_eq_zero.mpr (hc'.symm.trans (q.commutes c).symm))

theorem move_independent {a : K} {y : Fin d → K} {e : ℂ →+* K}
    (hy : AlgebraicIndependent (constants a) y) (he : ∀ c, e c ∈ constants a) :
    Function.Injective (eval₂Hom e y) := by
  let f := e.codRestrict (constants a) he
  intro p r h
  apply MvPolynomial.map_injective f f.injective
  apply algebraicIndependent_iff_injective_aeval.mp hy
  rw [aeval_eq_eval₂Hom,aeval_eq_eval₂Hom,eval₂Hom_map_hom,eval₂Hom_map_hom]
  exact h

def preserves (n : ℕ) (e : ℂ →+* K) (z : Signals n → K) :=
  ∀ d, d ≤ n → ∀ u : Fin d → Signals n,
    AlgebraicIndependent ℂ (z ∘ u) → Function.Injective (eval₂Hom e (z ∘ u))

theorem transport {e : ℂ →+* K} {z : Signals n → K} (hc : ClosedG V) (ha : Agree signals V z e)
    (he : preserves n e z) (u : Fin d → Signals n) (hd : d ≤ n)
    (hi : AlgebraicIndependent ℂ (z ∘ u)) :
    Dominant (locus V e z) (fun p => signals p ∘ u) := by
  intro f hf h t
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at h ⊢
  have hzero : P = 0 := he d hd u hi ((locus_reflect hc ha u P h).trans (map_zero _).symm)
  rw [hzero,map_zero]

def values (q : (Point n → ℂ) →ₐ[ℂ] K) : Signals n → K :=
  fun i => q (fun p => signals p i)

theorem preserve_free [IsAlgClosed K] (hn : 0 < n) (hv : Hyp V) (hq : Generic V q)
    {e : ℂ →+* K} (ha : Agree signals V (values q) e) (he : preserves n e (values q)) :
    Free (locus V e (values q)) := by
  intro a hne c
  let A : Rows 1 n := fun _ => a
  have hs (i : Coord 1) (hi : ∀ c, ∃ p ∈ V, coords (pairMap A p) i ≠ c) :
      ∃ p ∈ locus V e (values q), coords (pairMap A p) i ≠ c := by
    let u := fun _ : Fin 1 => test A i
    have hI : AlgebraicIndependent ℂ (values q ∘ u) := by
      change AlgebraicIndependent ℂ (fun _ : Fin 1 => q (fun p => signals p (test A i)))
      simp_rw [test_spec]
      exact single_independence hv.1 hq A i hi
    have hD := transport hv.1 ha he u hn hI
    by_contra! hn'
    have hh := hD _ ((Poly.x 0).sub (Poly.c c)) (fun p hp => by
      change signals p (test A i) - c = 0
      rw [test_spec,hn' p hp,sub_self]) (fun _ => c+1)
    simp at hh
  exact ⟨hs (.inl 0) (fun b => (hv.2.2.1 a hne b).1),
    hs (.inr 0) (fun b => (hv.2.2.1 a hne b).2)⟩

theorem preserve_rotund (hv : Hyp V) (hq : Generic V q) {e : ℂ →+* K}
    (ha : Agree signals V (values q) e) (he : preserves n e (values q)) :
    Rotund (locus V e (values q)) := by
  intro k hk hkn A hA
  obtain ⟨s,hs⟩ := hv.2.2.2 k hk hkn A hA
  let u := test A ∘ s
  have hI : AlgebraicIndependent ℂ (values q ∘ u) := by
    change AlgebraicIndependent ℂ (fun j => q (fun p => signals p (test A (s j))))
    simp_rw [test_spec]
    exact indep_of_dominant hs fun f hf => q_project hv.1 hq A
      (hf.comp (fun x j => x (s j)) (fun _ => Poly.x _))
  refine ⟨s,?_⟩
  have hD := transport hv.1 ha he u hkn hI
  simpa only [Function.comp_def,u,test_spec] using hD
end EAC.ResultI
end
