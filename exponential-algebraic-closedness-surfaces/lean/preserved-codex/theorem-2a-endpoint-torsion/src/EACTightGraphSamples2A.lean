module
public import EACTightSampleMonomials2A
public import EACTightRankDrop2A

/-!
# Theorem 2A. The generic graph sample as a rank-bounded family

A Zariski-generic ultrafilter of paired points on the actual graph
inherits the printed dimension bound and nonconstancy of every
argument row and torus character. A new sample index need not
itself be a point of a variety.
-/
@[expose] public section
noncomputable section
open Set Filter EAC.ResultI
namespace EAC.Theorem2A
variable {ι K : Type} {m : ℕ} {U : Ultrafilter ι}

theorem alg_constant [Field K] [Algebra ℂ K] {x : K} (h : IsAlgebraic ℂ x) :
    ∃ t : ℂ, algebraMap ℂ K t = x := by
  have hm := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at hm
  exact IntermediateField.mem_bot.mp hm

theorem regular_transcendental [Field K] [Algebra ℂ K] {V : Set (Point m)}
    {q : (Point m → ℂ) →ₐ[ℂ] K} (hc : ClosedG V) (hq : Generic V q)
    {F : Point m → ℂ} (hr : RegularFn F) (hne : ∀ c : ℂ, ∃ p ∈ V, F p ≠ c) :
    Transcendental ℂ (q F) := by
  intro ha
  obtain ⟨c,he⟩ := alg_constant ha
  obtain ⟨g,h,hg,hh,heq⟩ := hr
  obtain ⟨p,hp,hne'⟩ := hne c
  have hz := q_zero hq (f := F * (fun p => h (coords p))) (g := fun p => g (coords p))
    (fun p hp => (heq p (hc.1 p hp)).2)
  rw [map_mul,← he] at hz
  have hh' : q ((fun p => g (coords p)) - (algebraMap ℂ (Point m → ℂ) c) *
      (fun p => h (coords p))) = 0 := by
    rw [map_sub,map_mul,AlgHom.commutes,hz,sub_self]
  have he' := sub_eq_zero.mp (hq.2 _ (hg.sub ((Poly.c c).mul hh)) hh' p hp)
  exact hne' (mul_right_cancel₀ (heq p (hc.1 p hp)).1
    ((heq p (hc.1 p hp)).2.trans he'))

def arguments (U : Ultrafilter ι) (x : ι → Vec m) : Fin m → Ultra U :=
  fun j => sample U (fun i => x i j)

def endpoints (U : Ultrafilter ι) (x : ι → Vec m) : Fin m → Ultra U :=
  fun j => sampleExp U (fun i => x i j)

def allValues (U : Ultrafilter ι) (x : ι → Vec m) :=
  range (arguments U x) ∪ range (endpoints U x)

def rowArgument (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) :=
  sample U (fun i => lin b (x i))

structure SampleFold (U : Ultrafilter ι) (x : ι → Vec m) : Prop where
  bound : trank ℂ (allValues U x) ≤ m
  add : ∀ b : Row m, b ≠ 0 → Transcendental ℂ (rowArgument U x b)
  tor : ∀ b : Row m, b ≠ 0 → Transcendental ℂ (rowSample U x b)

theorem generic_fold_sample {V : Set (Point m)} {P : Ultrafilter (Point m)}
    (hv : Hyp V) (hf : Fold V) (hg : Generic V (sample P))
    (hx : ∀ᶠ p in (P : Filter (Point m)), graph p.1 = p) :
    SampleFold P Prod.fst := by
  have hy (b : Row m) : rowSample P Prod.fst b = sample P (fun p => chi b p.2) :=
    sample_eq.mpr (hx.mono fun p h =>
      (chi_expo b p.1).symm.trans (congrArg (chi b) (congrArg Prod.snd h)))
  have hu : allValues P Prod.fst ⊆ ran (sample P) coords := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr i,sample_eq.mpr (hx.mono fun p h => (congrFun (congrArg Prod.snd h) i).symm)⟩
  refine ⟨((geom _).cRk_mono hu).trans (rank_bound hg hf.2),?_,?_⟩
  · intro b hb
    exact regular_transcendental hv.1 hg
      (clear_pair (fun _ : Fin 1 => b) (Poly.x (Sum.inl 0 : Coord 1))) (fun c => (hv.2.2.1 b hb c).1)
  intro b hb
  rw [hy]
  exact regular_transcendental hv.1 hg
    (clear_pair (fun _ : Fin 1 => b) (Poly.x (Sum.inr 0 : Coord 1))) (fun c => (hv.2.2.1 b hb c).2)

end EAC.Theorem2A
end
