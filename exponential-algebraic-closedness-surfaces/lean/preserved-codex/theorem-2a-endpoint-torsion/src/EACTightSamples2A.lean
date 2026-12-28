module
public import EACTightRational2A
public import Mathlib.Order.Filter.FilterProduct

/-!
# Theorem 2A. Generic samples of actual complex points

If bad samples meet every principal open, retain them in an ultrafilter
carrying a generic point. The map from pointwise functions is precisely
the one used by the public dimension and generic-point API. This allows
finite arithmetic and graph conditions on the original samples.
-/
@[expose] public section
noncomputable section
open Set Filter EAC.ResultI
namespace EAC.Theorem2A

variable {ι : Type} {n : ℕ}

abbrev Ultra (U : Ultrafilter ι) := Germ (U : Filter ι) ℂ

instance ultraAlgebra (U : Ultrafilter ι) : Algebra ℂ (Ultra U) :=
  ((Germ.coeRingHom (U : Filter ι)).comp (algebraMap ℂ (ι → ℂ))).toAlgebra

instance ultraCharZero (U : Ultrafilter ι) : CharZero (Ultra U) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (Ultra U)).injective

def sample (U : Ultrafilter ι) : (ι → ℂ) →ₐ[ℂ] Ultra U :=
  { Germ.coeRingHom (U : Filter ι) with commutes' := fun _ => rfl }

variable {U : Ultrafilter ι} {f g : ι → ℂ}

theorem sample_eq : sample U f = sample U g ↔ f =ᶠ[(U : Filter ι)] g :=
  Germ.coe_eq

theorem sample_eq_const {c : ℂ} : sample U f = algebraMap ℂ (Ultra U) c ↔
    ∀ᶠ i in (U : Filter ι), f i = c := sample_eq

theorem sample_zero : sample U f = 0 ↔ ∀ᶠ i in (U : Filter ι), f i = 0 := by
  rw [← map_zero (sample U)]
  exact sample_eq

theorem sample_ne_zero : sample U f ≠ 0 ↔ ∀ᶠ i in (U : Filter ι), f i ≠ 0 := by
  rw [Ne,sample_zero]
  exact (Ultrafilter.eventually_not).symm

theorem sample_const (U : Ultrafilter ι) (c : ℂ) :
    sample U (fun _ => c) = algebraMap ℂ (Ultra U) c := rfl

theorem sample_surjective (U : Ultrafilter ι) : Function.Surjective (sample U) := by
  intro z
  induction z using Germ.inductionOn with
  | _ f => exact ⟨f,rfl⟩

/-- Every proper polynomial exclusion is represented by one nonempty principal open. -/
def Avoids (V : Set (Point n)) (B : Point n → Prop) : Prop :=
  ∃ f, Poly f ∧ (∃ p ∈ V, f (coords p) ≠ 0) ∧ ∀ p ∈ V, f (coords p) ≠ 0 → ¬B p

theorem Avoids.mono {V : Set (Point n)} {B C : Point n → Prop}
    (h : Avoids V B) (hs : ∀ p ∈ V, C p → B p) : Avoids V C := by
  obtain ⟨f,hf,ho,h⟩ := h
  exact ⟨f,hf,ho,fun p hp hn hc => h p hp hn (hs p hp hc)⟩

theorem Avoids.or {V : Set (Point n)} {B C : Point n → Prop}
    (hi : Irred V) (h : Avoids V B) (g : Avoids V C) : Avoids V (fun p => B p ∨ C p) := by
  obtain ⟨f,hf,⟨p,hp,hn⟩,ha⟩ := h
  obtain ⟨g,hg,⟨r,hr,hm⟩,hb⟩ := g
  refine ⟨_,hf.mul hg,?_,fun t ht hne h =>
    h.elim (ha t ht (left_ne_zero_of_mul hne)) (hb t ht (right_ne_zero_of_mul hne))⟩
  by_contra! hz
  exact (hi.2 f g hf hg hz).elim (fun he => hn (he p hp)) (fun he => hm (he r hr))

theorem generic_samples {V : Set (Point n)} {B : Point n → Prop}
    (hi : Irred V) (hd : ¬Avoids V B) :
    ∃ U : Ultrafilter (Point n), Generic V (sample U) ∧
      ∀ᶠ p in (U : Filter (Point n)), p ∈ V ∧ B p := by
  classical
  let F : Filter (Point n) := {
    sets := {s | ∃ f, Poly f ∧ (∃ p ∈ V, f (coords p) ≠ 0) ∧
        ∀ p ∈ V, B p → f (coords p) ≠ 0 → p ∈ s}
    univ_sets := by
      obtain ⟨p,hp⟩ := hi.1
      exact ⟨_,Poly.c 1,⟨p,hp,one_ne_zero⟩,fun _ _ _ _ => trivial⟩
    sets_of_superset := by
      rintro s t ⟨f,hf,ho,h⟩ hst
      exact ⟨f,hf,ho,fun p hp hb hn => hst (h p hp hb hn)⟩
    inter_sets := by
      rintro s t ⟨f,hf,⟨p,hp,hn⟩,ha⟩ ⟨g,hg,⟨r,hr,hm⟩,hb⟩
      refine ⟨_,hf.mul hg,?_,fun x hx hc he => ⟨ha x hx hc (left_ne_zero_of_mul he),
        hb x hx hc (right_ne_zero_of_mul he)⟩⟩
      by_contra! hz
      exact (hi.2 f g hf hg hz).elim (fun he => hn (he p hp)) (fun he => hm (he r hr)) }
  have : NeBot F := by
    rw [neBot_iff]
    intro h
    have e : ∅ ∈ F := h.symm ▸ (show ∅ ∈ (⊥ : Filter (Point n)) from by simp)
    obtain ⟨f,hf,ho,h⟩ := e
    exact hd ⟨f,hf,ho,fun p hp hn hb => h p hp hb hn⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le F
  obtain ⟨p,hp⟩ := hi.1
  have he : ∀ᶠ p in (U : Filter (Point n)), p ∈ V ∧ B p :=
    hU (show {p | p ∈ V ∧ B p} ∈ F from
      ⟨_,Poly.c 1,⟨p,hp,one_ne_zero⟩,fun x hx hb _ => ⟨hx,hb⟩⟩)
  refine ⟨U,⟨fun f hf => sample_zero.mpr (he.mono fun t ht => hf t ht.1),?_⟩,he⟩
  intro f hf hz t ht
  by_contra hn
  have hh : ∀ᶠ x in (U : Filter (Point n)), f (coords x) ≠ 0 :=
    hU (show {x | f (coords x) ≠ 0} ∈ F from ⟨f,hf,⟨t,ht,hn⟩,fun _ _ _ h => h⟩)
  exact (sample_ne_zero.mpr hh) hz

theorem avoids_of_generic_samples {V : Set (Point n)} {B : Point n → Prop}
    (hi : Irred V)
    (h : ∀ U : Ultrafilter (Point n), Generic V (sample U) →
      (∀ᶠ p in (U : Filter (Point n)), p ∈ V ∧ B p) → False) : Avoids V B := by
  by_contra hn
  obtain ⟨U,hu,hb⟩ := generic_samples hi hn
  exact h U hu hb

end EAC.Theorem2A
end
