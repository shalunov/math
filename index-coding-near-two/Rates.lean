module

public import Bipartite
public import Separation

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

variable {i j k : I}


def rates (G : Graph I) := {x : ℝ | ∃ t ℓ : ℕ, 0 < t ∧ Binary G t ℓ ∧ (ℓ:ℝ)/t = x}
def linOver (G : Graph I) (K : Type*) [Field K] (x : ℝ) :=
  ∃ b c : ℕ, 0 < b ∧ (∃ C : (I → packets K b) →ₗ[K] packets K c, Valid G C) ∧ (c:ℝ)/b = x
def linearRates (G : Graph I) :=
  {x : ℝ | ∃ (K : Type) (h : Field K), Finite K ∧ @linOver I G K h x}

def beta (G : Graph I) := sInf (rates G)
def betaLin (G : Graph I) := sInf (linearRates G)

lemma rates_below (G : Graph I) : BddBelow (rates G) := by
  refine ⟨0,?_⟩
  rintro _ ⟨t,ℓ,ht,hC,rfl⟩
  positivity

lemma linear_below (G : Graph I) : BddBelow (linearRates G) := by
  refine ⟨0,?_⟩
  rintro _ ⟨K,hK,hf,b,c,hb,hC,rfl⟩
  positivity

section
variable [Fintype I]
def sendAll (K : Type*) [Field K] (I : Type*) [Fintype I] :
    (I → packets K 1) →ₗ[K] packets K (Fintype.card I) where
  toFun x i := x ((Fintype.equivFin I).symm i) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sendAll_valid (K : Type*) [Field K] (G : Graph I) : Valid G (sendAll K I) := by
  intro i x y h _
  ext a
  rw [Subsingleton.elim a 0]
  simpa [sendAll] using congrFun h (Fintype.equivFin I i)

lemma rates_nonempty (G : Graph I) : (rates G).Nonempty := by
  exact ⟨_,1,Fintype.card I,by decide,⟨_,sendAll_valid (ZMod 2) G⟩,rfl⟩

lemma linear_nonempty (G : Graph I) : (linearRates G).Nonempty := by
  exact ⟨_,ZMod 2,inferInstance,inferInstance,1,Fintype.card I,by decide,
    ⟨_,sendAll_valid (ZMod 2) G⟩,rfl⟩

lemma near_two_iff (G : Graph I) :
    beta G ≤ 2 ↔ ∀ ε : ℝ, 0 < ε → ∃ t ℓ : ℕ, 0 < t ∧ Binary G t ℓ ∧ (ℓ:ℝ)/t < 2+ε := by
  constructor
  · intro h ε hε
    by_contra hn
    have hu : 2+ε ≤ beta G := by
      apply le_csInf (rates_nonempty G)
      rintro _ ⟨t,ℓ,ht,hC,rfl⟩
      exact le_of_not_gt (fun h => hn ⟨_,_,ht,hC,h⟩)
    linarith
  · intro h
    by_contra! hn
    obtain ⟨t,ℓ,ht,hC,hℓ⟩ := h (beta G - 2) (by linarith)
    have hu : beta G ≤ (ℓ:ℝ)/t := csInf_le (rates_below G) ⟨_,_,ht,hC,rfl⟩
    linarith

lemma two_linear (h : beta G ≤ 2) : betaLin G ≤ 2 := by
  obtain ⟨f,hf,hC⟩ := threshold ((near_two_iff G).mp h)
  apply csInf_le (linear_below G)
  exact ⟨ZMod 2,inferInstance,inferInstance,1,2,by decide,⟨_,hC (ZMod 2)⟩,by norm_num⟩
end

theorem unbounded {B M : ℝ} (hB : 2 < B) (hM : 0 < M) :
    ∃ (I : Type) (_ : Finite I) (G : Graph I),
      2 < beta G ∧ beta G < B ∧ M < betaLin G := by
  let m : ℝ := max M 2
  obtain ⟨I,hI,G,⟨t,ℓ,ht,hC,hr⟩,hu⟩ := separate.{0} hB (show 0 < m+1 by unfold m;positivity)
  letI := Fintype.ofFinite I
  have hl : m+1 ≤ betaLin G := by
    apply le_csInf (linear_nonempty G)
    rintro _ ⟨K,k,hf,b,c,hb,⟨C,hc⟩,rfl⟩
    exact (hu K b c hb C hc).le
  have hh : beta G ≤ (ℓ:ℝ)/t := csInf_le (rates_below G) ⟨_,_,ht,hC,rfl⟩
  refine ⟨I,hI,G,?_,hh.trans_lt hr,?_⟩
  · by_contra! h
    have he : 2 ≤ m := le_max_right _ _
    linarith [two_linear h]
  · have he : M ≤ m := le_max_left _ _
    linarith
end Index

#print axioms Index.unbounded
#check Index.unbounded
