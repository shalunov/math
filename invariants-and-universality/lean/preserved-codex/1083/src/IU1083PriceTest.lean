import IU1083Dyadic

/-! Express the strict price bound in the membership language. Only
natural variables, graph witnesses for finite counts, and arithmetic
already derived over Basic are used. -/
noncomputable section
namespace IU1083.FO.Counts
open IU1082 IUActualGroundForcing ZFSet Represented Numbers Text IU1083.Bracket
open scoped ENNReal
variable {M U V : Z} {n : ℕ}

def Test (M t l c d u v : Z) :=
  ∃ w ∈ M, Plus u v w ∧ ∃ e ∈ M, Pow c e ∧ ∃ x ∈ M, Plus w e x ∧
    ∃ f ∈ M, Pow l f ∧ ∃ y ∈ M, Times t f y ∧ ∃ g ∈ M, Pow d g ∧
    ∃ z ∈ M, Plus y g z ∧ (x ∈ z ∨ x = z)

def Check (M U V t k r m : Z) :=
  ∃ d ∈ M, Plus m r d ∧ ∃ l ∈ M, Plus d k l ∧ ∃ c ∈ M, Plus m k c ∧
    ∃ u ∈ M, Number u ∧ Bound M U l u ∧ ∃ v ∈ M, Number v ∧ Bound M V l v ∧
      Test M t l c d u v

def Tight (M U V t k : Z) := ∃ r ∈ M, Number r ∧ ∀ m ∈ M, Number m → Check M U V t k r m

theorem test_def (t l c d u v : Fin n) :
    Represented (fun M e => Test M (e t) (e l) (e c) (e d) (e u) (e v)) := by
  unfold Test
  apply Represented.some
  apply both
  · apply plus_def
  apply Represented.some
  apply both
  · apply pow_def
  apply Represented.some
  apply both
  · apply plus_def
  apply Represented.some
  apply both
  · apply pow_def
  apply Represented.some
  apply both
  · apply times_def
  apply Represented.some
  apply both
  · apply pow_def
  apply Represented.some
  apply both
  · apply plus_def
  apply either
  · apply member
  · apply equal

theorem check_def (U V t k r m : Fin n) :
    Represented (fun M e => Check M (e U) (e V) (e t) (e k) (e r) (e m)) := by
  unfold Check
  apply Represented.some
  apply both
  · apply plus_def
  apply Represented.some
  apply both
  · apply plus_def
  apply Represented.some
  apply both
  · apply plus_def
  apply Represented.some
  apply both
  · apply number_def
  apply both
  · apply bound_def
  apply Represented.some
  apply both
  · apply number_def
  apply both
  · apply bound_def
  · apply test_def

theorem tight_def (U V t k : Fin n) :
    Represented (fun M e => Tight M (e U) (e V) (e t) (e k)) := by
  unfold Tight
  apply Represented.some
  apply both
  · apply number_def
  apply every
  apply arr
  · apply number_def
  · apply check_def

theorem eliminate (b : Basic M) (i : ℕ) (p : Z → Prop) :
    (∃ x ∈ M, x = nat i ∧ p x) ↔ p (nat i) :=
  ⟨fun ⟨_,_,rfl,h⟩ => h,fun h => ⟨_,natural b i,rfl,h⟩⟩

theorem pow_iff (i : ℕ) (v : Z) : Pow (nat i) v ↔ v = nat (2^i) := by
  simp [Pow,nat_injective.eq_iff]

theorem test_iff (b : Basic M) (t l c d u v : ℕ) :
    Test M (nat t) (nat l) (nat c) (nat d) (nat u) (nat v) ↔
      u+v+2^c ≤ t*2^l+2^d := by
  simp only [Test,Plus,Times,binary_iff,pow_iff,eliminate b,nat_lt,nat_injective.eq_iff,
    le_iff_lt_or_eq]

theorem check_iff (b : Basic M) (t k r m : ℕ) :
    Check M U V (nat t) (nat k) (nat r) (nat m) ↔
      (marked U (m+r+k)).card + (marked V (m+r+k)).card + 2^(m+k) ≤
        t*2^(m+r+k) + 2^(m+r) := by
  simp only [Check,Plus,binary_iff,eliminate b]
  constructor
  · rintro ⟨_,_,⟨u,rfl⟩,hu,_,_,⟨v,rfl⟩,hv,h⟩
    exact (add_le_add_left (Nat.add_le_add ((bound_iff b _ _).mp hu)
      ((bound_iff b _ _).mp hv)) _).trans ((test_iff b _ _ _ _ _ _).mp h)
  · intro h
    exact ⟨_,natural b _,⟨_,rfl⟩,(bound_iff b _ _).mpr le_rfl,
      _,natural b _,⟨_,rfl⟩,(bound_iff b _ _).mpr le_rfl,(test_iff b _ _ _ _ _ _).mpr h⟩

theorem tight_iff (b : Basic M) (t k : ℕ) :
    Tight M U V (nat t) (nat k) ↔ price U + price V < (t : ℝ≥0∞) + err k := by
  rw [strict]
  constructor
  · rintro ⟨_,_,⟨r,rfl⟩,h⟩
    exact ⟨r,fun m => (check_iff b t k r m).mp (h _ (natural b m) ⟨m,rfl⟩)⟩
  · rintro ⟨r,h⟩
    refine ⟨_,natural b r,⟨r,rfl⟩,?_⟩
    rintro _ _ ⟨m,rfl⟩
    exact (check_iff b _ _ _ _).mpr (h m)

end IU1083.FO.Counts
