module

public import Parameters

/-! Parameter choice for the explicit two-characteristic graph. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Index
open Real
open scoped Classical
variable {d m j : ℕ} {B M : ℝ}

universe u

def Hard {I : Type*} (G : Graph I) (M : ℝ) : Prop :=
  ∀ (K : Type u) [Field K] (b c : ℕ), 0 < b →
    ∀ C : (I → packets K b) →ₗ[K] packets K c, Valid G C → M < (c:ℝ)/b

theorem separate (hB : 2 < B) (hM : 0 < M) :
    ∃ (I : Type) (_ : Finite I) (G : Graph I),
      (∃ t ℓ : ℕ, 0 < t ∧ Binary G t ℓ ∧ (ℓ:ℝ)/t < B) ∧ Hard.{u,0} G M := by
  obtain ⟨d,m,hd,hm,h₁,h₂⟩ := parameters hB hM
  obtain ⟨r,hr⟩ := size_exists (p:=2) (by decide) hd
  obtain ⟨s,hs⟩ := size_exists (p:=3) (by decide) hd
  letI : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  letI : Fintype (GaloisField 3 s) := Fintype.ofFinite _
  refine ⟨_,inferInstanceAs (Finite (PairGraph (GaloisField 2 r) (GaloisField 3 s) d m)),
    paired (GaloisField 2 r) (GaloisField 3 s) d m,approaching hd hr hs h₁,?_⟩
  intro K _ b c hb C hC
  exact h₂.trans_le (join_rate_lower hd hm hr hs hb C hC)

end Index

#print axioms Index.separate
#check Index.separate
