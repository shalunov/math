module
public import SlabSpread14
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.NoetherNormalization

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative.Slab
variable {K Q : Type*} [Field K] [CommRing Q] [Algebra K Q] {s k n : ℕ}
local notation "P" => MvPolynomial (Fin s) K

/-- Degree-filtered representatives for a finite normalization. -/
def HasRep (g : P →ₐ[K] Q) (y : Fin k → Q) (N : ℕ) (z : Q) : Prop :=
  ∃ c : Fin k → P, (∀ j, (c j).totalDegree ≤ N) ∧ ∑ j, g (c j) * y j = z

theorem HasRep.mono {g : P →ₐ[K] Q} {y : Fin k → Q} {N N' : ℕ} {z : Q}
    (h : HasRep g y N z) (hN : N ≤ N') : HasRep g y N' z := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,fun i => (hc i).trans hN,he⟩

theorem HasRep.step {g : P →ₐ[K] Q} {y : Fin k → Q} {z x : Q} {D N : ℕ}
    (h : HasRep g y N z) (step : ∀ j, HasRep g y D (x*y j)) :
    HasRep g y (N+D) (x*z) := by
  classical
  obtain ⟨c,hc,rfl⟩ := h
  choose t ht he using step
  refine ⟨fun l => ∑ j, c j * t j l, fun l => totalDegree_finsetSum_le (fun j _ =>
    (totalDegree_mul ..).trans (Nat.add_le_add (hc j) (ht j l))),?_⟩
  simp only [map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, he]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem HasRep.word {g : P →ₐ[K] Q} {y : Fin k → Q} {x : Fin n → Q} {D : ℕ}
    (init : HasRep g y D 1) (step : ∀ i j, HasRep g y D (x i * y j)) (l : List (Fin n)) :
    HasRep g y ((l.length+1)*D) ((l.map x).prod) := by
  induction l with
  | nil => simpa using init
  | cons i l ih =>
    simpa [Nat.add_mul, Nat.mul_add] using (ih.step (step i))

theorem finite_transition {g : P →ₐ[K] Q} (hfin : g.Finite) (x : Fin n → Q) :
    ∃ (k : ℕ) (y : Fin k → Q) (D : ℕ), HasRep g y D 1 ∧ ∀ i j, HasRep g y D (x i * y j) := by
  classical
  let := g.toRingHom.toAlgebra
  let : Module.Finite P Q := hfin
  obtain ⟨k,y,hy⟩ := Module.Finite.exists_fin (R := P) (M := Q)
  have rep (z : Q) : ∃ c : Fin k → P, ∑ j, g (c j) * y j = z := by
    have h : z ∈ Submodule.span P (Set.range y) := by rw [hy]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun P).mp h
  obtain ⟨c,hc⟩ := rep 1
  choose t ht using fun i j => rep (x i * y j)
  let D := (Finset.univ.sup (fun j => (c j).totalDegree)) +
    Finset.univ.sup (fun ijl : Fin n × Fin k × Fin k => (t ijl.1 ijl.2.1 ijl.2.2).totalDegree)
  refine ⟨k,y,D,⟨c,fun j => ?_,hc⟩,fun i j => ⟨t i j,fun l => ?_,ht i j⟩⟩
  · exact (Finset.le_sup (f := fun j => (c j).totalDegree) (Finset.mem_univ j)).trans
      (Nat.le_add_right ..)
  · exact (Finset.le_sup (f := fun ijl : Fin n × Fin k × Fin k =>
      (t ijl.1 ijl.2.1 ijl.2.2).totalDegree) (Finset.mem_univ (i,j,l))).trans
      (Nat.le_add_left ..)

/-- The degree-filtered polynomial coefficient space has exactly the box size,
    independent of the filtration of the original quotient. -/
theorem finrank_restrictDegree (N : ℕ) :
    Module.finrank K (restrictDegree (Fin s) K N) = (N+1)^s := by
  classical
  let S := {b : Fin s →₀ ℕ // ∀ i, b i ≤ N}
  let e : S ≃ (Fin s → Fin (N+1)) :=
    { toFun := fun b i => ⟨b.val i,Nat.lt_succ_of_le (b.property i)⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),fun i =>
        Nat.le_of_lt_succ (f i).isLt⟩
      left_inv := fun b => by apply Subtype.ext; ext i; rfl
      right_inv := fun f => by ext i; rfl }
  let : Fintype S := Fintype.ofEquiv _ e.symm
  have b : Module.Basis S K (restrictDegree (Fin s) K N) :=
    basisRestrictSupport K (Set.ofPred fun b => ∀ i, b i ≤ N)
  rw [Module.finrank_eq_card_basis b,Fintype.card_congr e]
  simp

/-- Bound for any finite set with representatives of the specified degree. -/
theorem rep_span_bound (g : P →ₐ[K] Q) (y : Fin k → Q) (N : ℕ) {T : Set Q}
    (hT : ∀ z ∈ T, HasRep g y N z) :
    Module.finrank K (Submodule.span K T) ≤ k*(N+1)^s := by
  classical
  let V := restrictDegree (Fin s) K N
  let map : (Fin k → V) →ₗ[K] Q :=
    { toFun := fun c => ∑ j, g ((c j : V) : P) * y j
      map_add' := fun a b => by simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun r a => by
        dsimp
        simp only [map_smul,smul_mul_assoc,Finset.smul_sum] }
  have H : Submodule.span K T ≤ LinearMap.range map := by
    refine Submodule.span_le.mpr (fun z hz => ?_)
    obtain ⟨c,hc,he⟩ := hT z hz
    exact ⟨fun j => ⟨c j,restrictTotalDegree_le_restrictDegree _ _ _
      ((mem_restrictTotalDegree _ _ _).mpr (hc j))⟩,he⟩
  have hh := (Submodule.finrank_mono H).trans map.finrank_range_le
  simpa [V,Module.finrank_pi_fintype, finrank_restrictDegree] using hh

/-- Actual positive exponent cube used in the slab count. -/
def natBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  Finset.univ.image fun a : Fin n → Fin (M+1) => (fun i => ((a i).val : ℤ))

theorem card_natBox (n M : ℕ) : (natBox n M).card = (M+1)^n := by
  classical
  have inj : Function.Injective (fun (a : Fin n → Fin (M+1)) (i : Fin n) =>
      ((a i).val : ℤ)) := by
    intro a b h
    ext i
    have eq : ((a i).val : ℤ) = ((b i).val : ℤ) := congrFun h i
    exact_mod_cast eq
  simp [natBox,Finset.card_image_of_injective _ inj]

def boxWord (a : Fin n → ℕ) : List (Fin n) :=
  (List.ofFn (fun i => List.replicate (a i) i)).flatten

theorem boxWord_length (a : Fin n → ℕ) : (boxWord a).length = ∑ i, a i := by
  simp [boxWord,List.map_ofFn,Function.comp_def,List.sum_ofFn]

def standardUnit (i : Fin n) : Fin n → ℤ := Pi.single i 1

theorem boxWord_sum (a : Fin n → ℕ) : ((boxWord a).map standardUnit).sum =
    (fun i => (a i : ℤ)) := by
  classical
  simp only [boxWord,List.map_flatten,List.map_ofFn,Function.comp_def,List.map_replicate,
    List.sum_flatten,List.sum_replicate,List.sum_ofFn]
  ext i
  simp [Finset.sum_apply,standardUnit,Pi.single_apply]

theorem boxWord_prod (I : Ideal (LaurentRing K n)) (l : List (Fin n)) :
    ((l.map (fun i => (Ideal.Quotient.mkₐ K I) (single (standardUnit i) (1:K)))).prod) =
      (Ideal.Quotient.mkₐ K I) (single ((l.map standardUnit).sum) 1) := by
  induction l with
  | nil => exact (map_one (Ideal.Quotient.mkₐ K I)).symm
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,← map_mul,single_mul_single,mul_one]

/-- Filtration estimate for the actual image of all nonnegative exponent vectors
    in the quotient by the bad locus, from a finite polynomial normalization. -/
theorem hilbert_box_of_finite (I : Ideal (LaurentRing K n)) (g : P →ₐ[K] (LaurentRing K n ⧸ I))
    (hfin : g.Finite) : ∃ (k D : ℕ), ∀ M : ℕ,
      Module.finrank K (boxSpace I (natBox n M)) ≤ k*(((n*M+1)*D+1)^s) := by
  classical
  let x (i : Fin n) := (Ideal.Quotient.mkₐ K I) (single (standardUnit i) (1:K))
  obtain ⟨k,y,D,hi,hs⟩ := finite_transition hfin x
  refine ⟨k,D,fun M => rep_span_bound g y _ ?_⟩
  rintro z ⟨a,ha,rfl⟩
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
  let f (i : Fin n) := (u i).val
  have len : (boxWord f).length ≤ n*M := by
    rw [boxWord_length]
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := f) (g := fun _ => M)
      (fun i _ => Nat.le_of_lt_succ (u i).isLt)
  have h := HasRep.word hi hs (boxWord f)
  rw [show (List.map x (boxWord f)).prod = _ from boxWord_prod I _,boxWord_sum] at h
  exact h.mono (Nat.mul_le_mul_right D (Nat.add_le_add_right len 1))

/-- An intrinsic dimension ceiling on the quotient suffices. No normalization,
    Hilbert polynomial, presentation, or prescribed degree budget is assumed. -/
theorem hilbert_box (I : Ideal (LaurentRing K n)) (d : ℕ)
    (hd : ∀ m (z : Fin m → LaurentRing K n ⧸ I), AlgebraicIndependent K z → m ≤ d) :
    ∃ k : ℕ, ∀ M : ℕ,
      Module.finrank K (boxSpace I (natBox n M)) ≤ k*(M+1)^d := by
  classical
  cases subsingleton_or_nontrivial (LaurentRing K n ⧸ I) with
  | inl h =>
    refine ⟨0,fun M => ?_⟩
    simp only [zero_mul,nonpos_iff_eq_zero,Submodule.finrank_eq_zero]
    ext x
    rw [Subsingleton.elim x 0]
    simp
  | inr h =>
    obtain ⟨s,g,hinj,hfin⟩ := exists_finite_inj_algHom_of_fg K (LaurentRing K n ⧸ I)
    have hsd : s ≤ d := hd s _ ((MvPolynomial.algebraicIndependent_X (Fin s) K).map' hinj)
    obtain ⟨k,D,hk⟩ := hilbert_box_of_finite I g hfin
    let C := (n+1)*D+1
    refine ⟨k*C^s,fun M => (hk M).trans ?_⟩
    have harg : (n*M+1)*D+1 ≤ C*(M+1) := by dsimp [C]; nlinarith only [Nat.zero_le (n*D),Nat.zero_le (D*M),Nat.zero_le M]
    calc
      k * (((n*M+1)*D+1)^s) ≤ k * ((C*(M+1))^s) :=
        Nat.mul_le_mul_left k (Nat.pow_le_pow_left harg _)
      _ = k*C^s*(M+1)^s := by rw [mul_pow,mul_assoc]
      _ ≤ k*C^s*(M+1)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hsd)

/-- A codimension of at least two leaves enough box monomials after a number
    of slabs linear in the box diameter, with any fixed linear constant. -/
theorem eventual_slab_count (I : Ideal (LaurentRing K n)) {d : ℕ} (hcodim : d+2 ≤ n)
    (hd : ∀ m (z : Fin m → LaurentRing K n ⧸ I), AlgebraicIndependent K z → m ≤ d)
    (A : ℕ) : ∃ M₀, ∀ M ≥ M₀,
      A*(M+1)*Module.finrank K (boxSpace I (natBox n M)) < (natBox n M).card := by
  obtain ⟨k,hk⟩ := hilbert_box I d hd
  refine ⟨A*k,fun M hM => ?_⟩
  rw [card_natBox]
  calc
    A*(M+1)*Module.finrank K (boxSpace I (natBox n M)) ≤
        A*(M+1)*(k*(M+1)^d) := Nat.mul_le_mul_left _ (hk M)
    _ = A*k*(M+1)^(d+1) := by rw [pow_succ]; ring
    _ < (M+1)*(M+1)^(d+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (M+1)^(d+2) := by rw [pow_succ (M+1) (d+1)]; ring
    _ ≤ (M+1)^n := Nat.pow_le_pow_right (by omega) hcodim

end EAC.ResultI.Count.HP.Path.Relative.Slab
end
