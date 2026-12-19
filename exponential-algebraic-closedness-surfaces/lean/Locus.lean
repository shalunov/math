module
public import Specialize
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI
variable {n k : ℕ} {V : Set (Point n)} {K : Type} [Field K]

abbrev Signals (n : ℕ) := Coord n ⊕ (Fin n ⊕ (Row n ⊕ Row n))
def raw : Coord n → Signals n := Sum.inl
def inverse (i : Fin n) : Signals n := .inr (.inl i)
def row (a : Row n) : Signals n := .inr (.inr (.inl a))
def character (a : Row n) : Signals n := .inr (.inr (.inr a))
def signals (p : Point n) : Signals n → ℂ :=
  Sum.elim (coords p) (Sum.elim (fun i => (p.2 i)⁻¹)
    (Sum.elim (fun a => lin a p.1) (fun a => chi a p.2)))
def test (A : Rows k n) : Coord k → Signals n :=
  Sum.elim (fun i => row (A i)) (fun i => character (A i))
theorem test_spec (A : Rows k n) (p : Point n) (i : Coord k) :
    signals p (test A i) = coords (pairMap A p) i := by cases i <;> rfl

theorem signals_closed (hc : ClosedG V) (t : Signals n → ℂ)
    (ht : ∀ P : MvPolynomial (Signals n) ℂ, (∀ p ∈ V, eval (signals p) P = 0) →
      eval t P = 0) : ∃ p ∈ V, signals p = t := by
  have h : ∀ f, Poly f → (∀ p ∈ V, f (signals p) = 0) → f t = 0 := by
    intro f hf hv
    obtain ⟨P,hP⟩ := as_polynomial hf
    simp_rw [hP] at hv ⊢
    exact ht P hv
  let p : Point n := (fun i => t (raw (.inl i)), fun i => t (raw (.inr i)))
  have ec : (fun i => t (raw i)) = coords p := by funext i; cases i <;> rfl
  have hi : ∀ i, p.2 i * t (inverse i) = 1 := by
    intro i
    apply sub_eq_zero.mp
    exact h _ (((Poly.x (raw (.inr i))).mul (Poly.x (inverse i))).sub (Poly.c 1))
      (fun r hr => sub_eq_zero.mpr (mul_inv_cancel₀ (hc.1 r hr i)))
  have hp : Torus p.2 := fun i => left_ne_zero_of_mul ((hi i).symm ▸ one_ne_zero)
  have hv : p ∈ V := by
    refine hc.2 p hp fun f hf hz => ?_
    rw [← ec]
    exact h _ (hf.comp (fun x i => x (raw i)) (fun _ => Poly.x _)) hz
  have test_eq (A : Rows 1 n) (i : Coord 1) :
      signals p (test A i) = t (test A i) := by
    obtain ⟨g,d,hg,hd,hr⟩ := clear_pair A (Poly.x i)
    have he := h _ (((Poly.x (test A i)).mul (hd.comp
      (fun x i => x (raw i)) (fun _ => Poly.x _))).sub (hg.comp
      (fun x i => x (raw i)) (fun _ => Poly.x _))) (fun r hr' => by
        rw [test_spec]; exact sub_eq_zero.mpr (hr _ (hc.1 r hr')).2)
    rw [ec] at he
    rw [test_spec]
    exact mul_right_cancel₀ (hr p hp).1 ((hr p hp).2.trans (sub_eq_zero.mp he).symm)
  refine ⟨p,hv,?_⟩
  funext i
  rcases i with i | (i | (a | a))
  · exact congrFun ec.symm i
  · exact mul_left_cancel₀ (hp i) ((mul_inv_cancel₀ (hp i)).trans (hi i).symm)
  · exact test_eq (fun _ => a) (.inl 0)
  · exact test_eq (fun _ => a) (.inr 0)

def locus (V : Set (Point n)) (e : ℂ →+* K) (z : Signals n → K) :=
  {p ∈ V | ∀ P : MvPolynomial (Coord n) ℂ,
    eval₂Hom e (z ∘ raw) P = 0 → eval (coords p) P = 0}

theorem locus_closed (hc : ClosedG V) (e : ℂ →+* K) (z : Signals n → K) :
    ClosedG (locus V e z) := by
  refine ⟨fun p hp => hc.1 p hp.1,fun p hp h => ?_⟩
  exact ⟨hc.2 p hp (fun f hf hz => h f hf (fun r hr => hz r hr.1)),
    fun P hP => h _ (poly_eval P) (fun r hr => hr.2 P hP)⟩

theorem reindex_eval {ι κ : Type} (e : ℂ →+* K) (z : ι → K) (s : κ → ι)
    (P : MvPolynomial κ ℂ) :
    eval₂Hom e z (rename s P) = eval₂Hom e (z ∘ s) P := by
  let : Algebra ℂ K := e.toAlgebra
  exact aeval_rename s z P

theorem reindex_C {ι κ : Type} (t : ι → ℂ) (s : κ → ι) (P : MvPolynomial κ ℂ) :
    eval t (rename s P) = eval (t ∘ s) P := by
  simp only [← aeval_eq_eval,aeval_rename]

theorem locus_reflect (hc : ClosedG V) {e : ℂ →+* K} {z : Signals n → K}
    (ha : Agree signals V z e) {ι : Type} (u : ι → Signals n) (P : MvPolynomial ι ℂ)
    (hP : ∀ p ∈ locus V e z, eval (signals p ∘ u) P = 0) :
    eval₂Hom e (z ∘ u) P = 0 := by
  rw [← reindex_eval]
  by_contra hn
  obtain ⟨t,ht,he⟩ := realize_e e z _ hn
  obtain ⟨p,hp,rfl⟩ := signals_closed hc t (ha t he)
  rw [reindex_C] at ht
  refine ht (hP p ⟨hp,fun Q hQ => ?_⟩)
  rw [← reindex_eval] at hQ
  have hh := he _ hQ
  rw [reindex_C] at hh
  exact hh

theorem locus_irred (hc : ClosedG V) {e : ℂ →+* K} {z : Signals n → K}
    (ha : Agree signals V z e) : Irred (locus V e z) := by
  constructor
  · by_contra he
    have hl := locus_reflect hc ha raw 1 (fun p hp => (he ⟨p,hp⟩).elim)
    exact one_ne_zero ((map_one _).symm.trans hl)
  · intro f g hf hg h
    obtain ⟨P,hP⟩ := as_polynomial hf
    obtain ⟨Q,hQ⟩ := as_polynomial hg
    simp_rw [hP,hQ] at h ⊢
    have hh := locus_reflect hc ha raw (P*Q) (fun p hp => by rw [map_mul]; exact h p hp)
    rw [map_mul,mul_eq_zero] at hh
    exact hh.imp (fun he p hp => hp.2 P he) (fun he p hp => hp.2 Q he)
end EAC.ResultI
end
