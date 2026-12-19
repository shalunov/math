module
public import ContinueEnd
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {ι X : Type} [TopologicalSpace X]

structure CurveFamily (X ι : Type) [TopologicalSpace X] extends Parameters X where
  c : ι → X → ℂ
  q : ι → X → ℂ
  coeff : ∀ x i, UnitGerm (c i ∘ u x)
  phase : ∀ x i, MeromorphicAt (q i ∘ u x) 0
  varies : ∀ i j, i ≠ j → ∃ x, ¬ SamePart (q i ∘ u x) (q j ∘ u x)

namespace CurveFamily
variable (C : CurveFamily X ι) [T1Space X] [PreconnectedSpace X]
def b (x : X) (i : ι) := C.c i ∘ C.u x
def p (x : X) (i : ι) := C.q i ∘ C.u x
def S (s : Finset ι) (x : X) := exponentialSum s (C.b x) (C.p x)

theorem propagate (s : Finset ι) (a b : X)
    (hz : ∀ᶠ z in 𝓝[≠] (0:ℂ), C.S s a z = 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), C.S s b z = 0 := by
  let F (x : X) := ∑ i ∈ s, C.c i x * Complex.exp (C.q i x)
  have he (x : X) : F ∘ C.u x = C.S s x := by
    funext z
    simp only [F,Function.comp_apply,S,exponentialSum,Finset.sum_apply,term,CurveFamily.b,p]
  have ha (x : X) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (F ∘ C.u x) z := by
    rw [he]
    exact sum_regular s (fun i _ => (C.coeff x i).1) (fun i _ => C.phase x i)
  rw [← he] at hz ⊢
  exact C.toParameters.extend F ha a b hz

/-- A shortest vanishing relation propagates to a place separating
two phases. There every block is a proper subsum, contradicting
the local order bound. -/
theorem independent (s : Finset ι) (hs : s.Nonempty) (x : X) :
    ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), C.S s x z = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    intro hz
    obtain ⟨i,hi⟩ := hs
    by_cases hj : ∃ j ∈ s, i ≠ j
    · obtain ⟨j,hj,hij⟩ := hj
      obtain ⟨a,ha⟩ := C.varies i j hij
      exact separate_nonzero s (C.b a) (C.p a)
        (fun k _ => (C.coeff a k).1) (fun k _ => C.phase a k)
        ⟨i,hi,j,hj,ha⟩ (fun t ht hn => ih t ht hn a) (C.propagate s x a hz)
    · have he : s = {i} := by
        ext k
        rw [Finset.mem_singleton]
        exact ⟨fun h => (by_contra fun he => hj ⟨k,h,Ne.symm he⟩),fun h => h.symm ▸ hi⟩
      obtain ⟨z,hz',hn⟩ := (hz.and (C.coeff x i).2).exists
      simp only [S,he,exponentialSum,Finset.sum_singleton,term] at hz'
      exact mul_ne_zero hn (Complex.exp_ne_zero _) hz'

theorem grouped (s : Finset ι) (x : X) {d : ℕ} (hd : 0 < d) (a : ι → ℂ)
    (hlim : ∀ i ∈ s, Leading (C.p x i) d (a i))
    (hvar : ∃ i ∈ s, ∃ j ∈ s, a i ≠ a j) :
    ∃ (t : Finset ι) (E : EndData t), t.Nonempty ∧ E.d = d ∧ E.g = C.S s x := by
  classical
  obtain ⟨i,hi,j,hj,hij⟩ := hvar
  have hn : ¬ SamePart (C.p x i) (C.p x j) :=
    fun h => hij (h.lead hd (hlim i hi) (hlim j hj))
  obtain ⟨t,B,hsub,hrep,hB,hp,he⟩ := group_blocks s (C.b x) (C.p x)
    (fun k _ => (C.coeff x k).1) (fun k _ => C.phase x k)
    ⟨i,hi,j,hj,hn⟩ (fun t _ ht => C.independent t ht x)
  obtain ⟨k,hk,hek⟩ := hrep i hi
  obtain ⟨l,hl,hel⟩ := hrep j hj
  have hn' : a k ≠ a l := by
    rwa [← hek.lead hd (hlim i hi) (hlim k (hsub hk)),
         ← hel.lead hd (hlim j hj) (hlim l (hsub hl))]
  let E : EndData t := {
    b := fun m => B m.val
    p := fun m => C.p x m.val
    coeff := fun m => hB _ m.property
    phase := fun m => C.phase x m.val
    sep := fun m n h => hp _ m.property _ n.property (fun e => h (Subtype.ext e))
    d := d
    pos := hd
    a := fun m => a m.val
    limits := fun m => hlim _ (hsub m.property)
    distinct := ⟨⟨k,hk⟩,⟨l,hl⟩,hn'⟩ }
  refine ⟨t,E,⟨k,hk⟩,rfl,?_⟩
  exact (Finset.sum_coe_sort t (fun m => term (B m) (C.p x m))).trans he

theorem many (s : Finset ι) (x : X) {d : ℕ} (hd : 0 < d) (a : ι → ℂ)
    (hlim : ∀ i ∈ s, Leading (C.p x i) d (a i))
    (hvar : ∃ i ∈ s, ∃ j ∈ s, a i ≠ a j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ roots : Finset ℂ,
      c*T^d ≤ roots.card ∧ ∀ z ∈ roots, T < ‖z‖ ∧ ‖z‖ < 2*T ∧ C.S s x z⁻¹ = 0 := by
  obtain ⟨t,E,ht,rfl,he⟩ := C.grouped s x hd a hlim hvar
  let : Nonempty t := ht.to_subtype
  rw [← he]
  exact E.many
end CurveFamily
end EAC.ResultI
end
