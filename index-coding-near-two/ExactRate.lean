module

public import Axes
public import Kneser
public import Rates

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

variable {d n m : ℕ}

variable {F H : Type*} [Field F] [Field H] [Fintype F] [Fintype H]

lemma paired_cost (hd : 0 < d) {t ℓ : ℕ} (ht : 0 < t)
    (hC : Binary (paired F H d m) t ℓ) :
    ((2*(d+m):ℕ):ℝ)/d ≤ (ℓ:ℝ)/t := by
  letI := Fintype.ofFinite (PairGraph F H d m)
  obtain ⟨h⟩ := polymatroid ht hC
  let p : Tile d (2*(d+m)) → PairGraph F H d m := fun s => Sum.inl (s.node F)
  rw [div_le_iff₀ (by positivity),mul_comm ((ℓ:ℝ)/t)]
  refine kneser_lower h hd (by omega) p ?_ (fun s _ => h.cost s)
  intro s u hsu
  have hu := s.separated F u hd hsu
  exact ⟨fun e => hu.1 (Sum.inl.inj e), hu.2⟩

theorem exact_rate (hd : 0 < d) (hf : Size F d) (hh : Size H d) :
    beta (paired F H d m) = ((2*(d+m):ℕ):ℝ)/d := by
  letI := Fintype.ofFinite (PairGraph F H d m)
  apply le_antisymm
  · by_contra! hx
    obtain ⟨t,ℓ,ht,hC,hℓ⟩ := approaching hd hf hh hx
    exact hℓ.not_ge (csInf_le (rates_below _) ⟨_,_,ht,hC,rfl⟩)
  · apply le_csInf (rates_nonempty _)
    rintro _ ⟨t,ℓ,ht,hC,rfl⟩
    exact paired_cost hd ht hC

theorem linear_cost [CharP F 2] [CharP H 3] (hd : 0 < d) (hm : m ≤ d)
    (hf : Size F d) (hh : Size H d) :
    1 + (m:ℝ) / (36 * Real.sqrt (tests d)) ≤ betaLin (paired F H d m) := by
  letI := Fintype.ofFinite (PairGraph F H d m)
  apply le_csInf (linear_nonempty _)
  rintro _ ⟨K,hK,_,b,c,hb,⟨C,hC⟩,rfl⟩
  exact join_rate_lower hd hm hf hh hb C hC

end Index

#print axioms Index.exact_rate
#print axioms Index.linear_cost
#check Index.exact_rate
#check Index.linear_cost
