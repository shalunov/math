module
public import SuccessiveRootsRationalExtensionExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
open InvariantsUniversality.Coordinates
noncomputable section

abbrev Coeffs (I : Type u) := I →₀ ℤ
abbrev PresentationStage (S : Type u) (I : Type v) := S × Coeffs I

variable {S I E D : Type*} [AddCommGroup S] [AddCommGroup E] [AddCommGroup D]

def presentationStep (d : ℕ → I → S) (n : ℕ) : PresentationStage S I →+ PresentationStage S I where
  toFun a := (a.1 + assemble (d n) a.2, (n+2) • a.2)
  map_zero' := by simp
  map_add' a b := by
    apply Prod.ext
    · change a.1+b.1+assemble (d n) (a.2+b.2) =
        (a.1+assemble (d n) a.2)+(b.1+assemble (d n) b.2)
      rw [map_add]; abel
    · exact nsmul_add _ _ _

def presentationMap (e : S →+ E) (g : I → E) : PresentationStage S I →+ E :=
  e.coprod (assemble g)

theorem presentationMap_apply (e : S →+ E) (g : I → E) (a : PresentationStage S I) :
    presentationMap e g a = e a.1 + assemble g a.2 := rfl

theorem assemble_twist (e : S →+ E) (g g' : I → E) (h : I → S) (m : ℕ)
    (eq : ∀ i, g i = e (h i) + m • g' i) (z : Coeffs I) :
    assemble g z = e (assemble h z) + m • assemble g' z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,nsmul_add,hf,hg]; abel
  | single i t =>
    simp only [assemble_single,map_zsmul,eq,zsmul_add]
    rw [smul_comm t m]

theorem presentationStep_agree (e : S →+ E) (g : ℕ → I → E) (d : ℕ → I → S)
    (h : ∀ n i, g n i = e (d n i) + (n+2) • g (n+1) i) (n : ℕ) (a : PresentationStage S I) :
    presentationMap e (g (n+1)) (presentationStep d n a) = presentationMap e (g n) a := by
  simp only [presentationMap_apply, presentationStep,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [map_add,map_nsmul,assemble_twist e _ _ _ (n+2) (h n),add_assoc]

def samePresentationAdvance (d : ℕ → I → S) (n : ℕ) :
    ℕ → PresentationStage S I →+ PresentationStage S I
  | 0 => AddMonoidHom.id _
  | k+1 => (presentationStep d (n+k)).comp (samePresentationAdvance d n k)

theorem presentationAgreement_find (e : S →+ E) (g : ℕ → I → E) (d : ℕ → I → S)
    (h : ∀ n i, g n i = e (d n i) + (n+2) • g (n+1) i) (n k : ℕ) (a : PresentationStage S I) :
    presentationMap e (g (n+k)) (samePresentationAdvance d n k a) = presentationMap e (g n) a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [samePresentationAdvance,AddMonoidHom.comp_apply,← Nat.add_assoc,
      presentationStep_agree e g d h,ih]

theorem presentations_transfer
    (e : S →+ E) (f : S →+ D) (g : ℕ → I → E) (h : ℕ → I → D) (d : ℕ → I → S)
    (hg : ∀ n i, g n i = e (d n i) + (n+2) • g (n+1) i)
    (hh : ∀ n i, h n i = f (d n i) + (n+2) • h (n+1) i)
    (hinj : ∀ n, Function.Injective (presentationMap e (g n)))
    (hexh : ∀ x : E, ∃ (n : ℕ) (a : PresentationStage S I), presentationMap e (g n) a = x) :
    ∃ p : E →+ D, ∀ x : S, p (e x) = f x := by
  let result (x : E) : D := presentationMap f (h ((hexh x).choose)) ((hexh x).choose_spec.choose)
  have eq (n m : ℕ) (a b : PresentationStage S I)
      (he : presentationMap e (g n) a = presentationMap e (g m) b) :
      presentationMap f (h n) a = presentationMap f (h m) b := by
    let l := max n m
    have e₁ : n+(l-n)=l := Nat.add_sub_of_le (le_max_left _ _)
    have e₂ : m+(l-m)=l := Nat.add_sub_of_le (le_max_right _ _)
    have he₁ := presentationAgreement_find e g d hg n (l-n) a
    have he₂ := presentationAgreement_find e g d hg m (l-m) b
    rw [e₁] at he₁
    rw [e₂] at he₂
    have ha := hinj l (he₁.trans (he.trans he₂.symm))
    have hf₁ := presentationAgreement_find f h d hh n (l-n) a
    have hf₂ := presentationAgreement_find f h d hh m (l-m) b
    rw [e₁,ha] at hf₁; rw [e₂] at hf₂
    exact hf₁.symm.trans hf₂
  have evaluate (n : ℕ) (a : PresentationStage S I) :
      result (presentationMap e (g n) a) = presentationMap f (h n) a :=
    eq _ _ _ _ (hexh _).choose_spec.choose_spec
  let p : E →+ D := AddMonoidHom.mk' result (fun x y => by
    obtain ⟨n,a,ha⟩ := hexh x
    obtain ⟨m,b,hb⟩ := hexh y
    let l := max n m
    let a' := samePresentationAdvance d n (l-n) a
    let b' := samePresentationAdvance d m (l-m) b
    have r₁ := presentationAgreement_find e g d hg n (l-n) a
    have r₂ := presentationAgreement_find e g d hg m (l-m) b
    rw [Nat.add_sub_of_le (show n ≤ l from le_max_left n m),ha] at r₁
    rw [Nat.add_sub_of_le (show m ≤ l from le_max_right n m),hb] at r₂
    change presentationMap e (g l) a' = x at r₁
    change presentationMap e (g l) b' = y at r₂
    rw [← r₁,← r₂,← map_add,evaluate,evaluate,evaluate,map_add])
  refine ⟨p,fun x => ?_⟩
  rw [show e x = presentationMap e (g 0) (x,0) by simp [presentationMap_apply]]
  exact (evaluate 0 (x,0)).trans (by simp [presentationMap_apply])

def fracScale (n : ℕ) : ℚ := ((Nat.factorial (n+1) : ℕ) : ℚ)⁻¹

theorem fracScale_nonzero (n : ℕ) : fracScale n ≠ 0 :=
  inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n+1))

theorem fracScale_recurrence (n : ℕ) : fracScale n = (n+2) • fracScale (n+1) := by
  rw [nsmul_eq_mul, fracScale,fracScale,Nat.factorial_succ (n+1),Nat.cast_mul]
  have h (k : ℕ) : (k+2:ℚ) ≠ 0 := by positivity
  have hf : ((n+1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  push_cast
  field_simp
  ring

def rationalCoeffs {I : Type*} : (I →₀ ℤ) →+ (I →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

theorem rationalCoeffs_injective {I : Type*} : Function.Injective (rationalCoeffs (I:=I)) := by
  intro x y e
  ext i
  have h := congrArg (fun z : I →₀ ℚ => z i) e
  exact Int.cast_inj.mp h

theorem rationalCoeffs_cleared {I : Type*} (a : I →₀ ℚ) :
    ∃ (n : ℕ) (b : I →₀ ℤ), fracScale n • rationalCoeffs b = a := by
  classical
  let d := ∏ i ∈ a.support, (a i).den
  have hd : 0 < d := Finset.prod_pos (fun i _ => (a i).pos)
  let n := d
  let b := a.mapRange (fun q : ℚ =>
    q.num * ((Nat.factorial (n+1)/q.den : ℕ) : ℤ)) (by simp)
  refine ⟨n,b,?_⟩
  ext i
  rw [Finsupp.smul_apply,rationalCoeffs,Finsupp.mapRange.addMonoidHom_apply,Finsupp.mapRange_apply]
  unfold b
  rw [Finsupp.mapRange_apply]
  change fracScale n • (((a i).num * ((Nat.factorial (n+1)/(a i).den : ℕ):ℤ):ℤ):ℚ)=a i
  by_cases hi : i ∈ a.support
  · have hdv : (a i).den ∣ d := Finset.dvd_prod_of_mem _ hi
    have hc : (a i).den ∣ Nat.factorial (n+1) := hdv.trans (Nat.dvd_factorial hd (by dsimp [n]; omega))
    rw [smul_eq_mul,fracScale,Int.cast_mul,Int.cast_natCast,Nat.cast_div hc (by exact_mod_cast (a i).den_nz)]
    have e : ((a i).num : ℚ) / ((a i).den : ℚ) = a i := Rat.num_div_den (a i)
    conv_rhs => rw [← e]
    have hnz : ((n+1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
    field_simp
  · rw [Finsupp.notMem_support_iff.mp hi]
    simp

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.presentations_transfer
#print axioms InvariantsUniversality.SuccessiveRoots.rationalCoeffs_cleared
