module

public import Palette

@[expose] public section
set_option backward.privateInPublic true


noncomputable section
open HC HC4.Palette Finset Fintype
open scoped Classical
namespace HC4.Modular
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {R A : Type} [CommRing R] [CommRing A] {S : Finset ℚ} {n D L : ℕ}

/-- A fixed integer numerator table with one common, positive denominator. -/
lemma clear (S : Finset ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : ↥S → ℤ, ∀ k : ↥S, (c k : ℚ) = k.val * D := by
  let D := ∏ x ∈ S, x.den
  refine ⟨D,Finset.prod_pos (fun x _ => x.den_pos),?_⟩
  have h : ∀ k : ↥S, ∃ z : ℕ, D = k.val.den * z :=
    fun k => Finset.dvd_prod_of_mem Rat.den k.property
  choose z hz using h
  refine ⟨fun k => k.val.num * z k,fun k => ?_⟩
  rw [hz k]
  push_cast
  conv_rhs =>
    rw [←mul_assoc, Rat.mul_den_eq_num]

lemma pullback {p : Circuit (Cap S n)}
    (hp : p.eval (val S n) = result (vars ℚ n))
    (f : A →+* ℚ) (hf : Function.Injective f) (e : ↥S → A)
    (he : ∀ k : ↥S, f (e k) = k.val) (a : A →+* R) (v : Input n → R) :
    p.eval (Sum.elim (fun k => a (e k)) v) = result v := by
  let X : Input n → MvPolynomial (Input n) A := MvPolynomial.X
  let I : Cap S n → MvPolynomial (Input n) A := Sum.elim (fun k => MvPolynomial.C (e k)) X
  have h : p.eval I = result X := by
    apply MvPolynomial.map_injective f hf
    rw [Circuit.natural, result_map]
    have hX : (⇑(MvPolynomial.map f) ∘ X) = vars ℚ n := by
      funext i
      simp [X, vars]
    have hI : (⇑(MvPolynomial.map f) ∘ I) = val S n := by
      funext i
      cases i <;> simp [X,I,Palette.val,vars,he]
    rw [hX,hI]
    exact hp
  let m := MvPolynomial.eval₂Hom a v
  have h' := congrArg m h
  rw [Circuit.natural,result_map] at h'
  have hX : (⇑m ∘ X) = v := by funext i; simp [m,X]
  have hI : (⇑m ∘ I) = Sum.elim (fun k => a (e k)) v := by
    funext i
    cases i <;> simp [m,X,I]
  rw [hX,hI] at h'
  exact h'

abbrev Loc (D : ℕ) := Localization.Away (D : ℤ)

def inv (D : ℕ) : Loc D := IsLocalization.Away.invSelf (D : ℤ)

lemma inv_spec (D : ℕ) : (D : Loc D) * inv D = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S:=Loc D) (D:ℤ)
  rw [map_natCast] at h
  exact h

lemma into_rat (hd : 0 < D) : ∃ f : Loc D →+* ℚ, Function.Injective f := by
  have h : IsUnit ((Int.castRingHom ℚ) (D:ℤ)) := by
    apply isUnit_iff_ne_zero.mpr
    simpa using (show (D:ℚ) ≠ 0 by positivity)
  let f : Loc D →+* ℚ := IsLocalization.Away.lift (D:ℤ) h
  refine ⟨f,?_⟩
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨m,z,hz⟩ := IsLocalization.Away.surj (D:ℤ) x
  have h0 : z = 0 := by
    have h1 := congrArg f hz
    rw [map_mul,hx,zero_mul,eq_comm] at h1
    have h2 : f (algebraMap ℤ (Loc D) z) = (z:ℚ) :=
      IsLocalization.Away.lift_eq (D:ℤ) h z
    exact_mod_cast h2.symm.trans h1
  rw [h0,map_zero] at hz
  exact (IsLocalization.Away.algebraMap_pow_isUnit (S:=Loc D) (D:ℤ) m).mul_left_cancel
    (by rw [mul_comm _ x,hz,mul_zero])

lemma specialize_inverse {p : Circuit (Cap S n)}
    (hp : p.eval (val S n) = result (vars ℚ n))
    (hd : 0 < D) (c : ↥S → ℤ) (hc : ∀ k : ↥S, (c k : ℚ) = k.val * D)
    (t : R) (ht : (D:R) * t = 1) (v : Input n → R) :
    p.eval (Sum.elim (fun k => (c k : R)*t) v) = result v := by
  obtain ⟨f,hf⟩ := into_rat hd
  let e (k : ↥S) : Loc D := (c k : Loc D) * inv D
  have he (k : ↥S) : f (e k) = k.val := by
    have hi := congrArg f (inv_spec D)
    rw [map_mul,map_one,map_natCast] at hi
    unfold e
    rw [map_mul,map_intCast,hc,mul_assoc,hi,mul_one]
  have h : IsUnit ((Int.castRingHom R) (D:ℤ)) := by
    rw [map_natCast]
    exact ⟨⟨D,t,ht,(mul_comm _ _).trans ht⟩,rfl⟩
  let a : Loc D →+* R := IsLocalization.Away.lift (D:ℤ) h
  have hi := congrArg a (inv_spec D)
  rw [map_mul,map_one,map_natCast] at hi
  have hit : a (inv D) = t := by
    calc
      _ = ((D:R) * t) * a (inv D) := by rw [ht,one_mul]
      _ = t := by rw [mul_comm (D:R) t,mul_assoc,hi,mul_one]
  have he' : (fun k => a (e k)) = (fun k => (c k : R)*t) := by
    funext k
    simp only [e,map_mul,map_intCast,hit]
  rw [← he']
  exact pullback hp f hf e he a v

def count (v : Input n → ℕ) :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    (v (0,i,j,k) * v (1,i,j,l)) * (v (2,i,k,l) * v (3,j,k,l))

lemma count_le (v : Input n → ℕ) (B : ℕ) (hv : ∀ x, v x ≤ B) : count v ≤ n^4*B^4 := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, ∑ _l : Fin n, B^4 := by
      unfold count
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => ?_))))
      exact (Nat.mul_le_mul (Nat.mul_le_mul (hv _) (hv _))
        (Nat.mul_le_mul (hv _) (hv _))).trans (le_of_eq (by ring))
    _ = _ := by simp; ring

lemma inverse_mod (D L : ℕ) : (D : ZMod (modulus D L)) * (-(L : ZMod (modulus D L))) = 1 := by
  have h : ((D: ZMod (modulus D L))*L)+1=0 := by
    rw [← Nat.cast_mul,← Nat.cast_one (R:=ZMod (modulus D L)),← Nat.cast_add]
    exact ZMod.natCast_self (modulus D L)
  rw [mul_neg,neg_eq_iff_add_eq_zero]
  exact h

def residue (D L : ℕ) (z : ℤ) : ZMod (modulus D L) := (z:ZMod (modulus D L)) * (-L : ZMod (modulus D L))

lemma exact_value {p : Circuit (Cap S n)}
    (hp : p.eval (val S n) = result (vars ℚ n))
    (hd : 0 < D) (c : ↥S → ℤ) (hc : ∀ k : ↥S, (c k : ℚ) = k.val * D)
    (v : Input n → ℕ) (hv : count v ≤ L) :
    (p.eval (Sum.elim (fun k => residue D L (c k)) (fun i => (v i : ZMod (modulus D L))))).val =
      count v := by
  unfold residue
  rw [specialize_inverse hp hd c hc _ (inverse_mod D L),result_eq]
  have hm : count v < modulus D L := Nat.lt_succ_of_le (hv.trans (Nat.le_mul_of_pos_left _ hd))
  convert ZMod.val_natCast_of_lt hm using 2
  simp [count]

/-- The same circuit works at every input bit bound B. Only the modulus and the
interpretation of the fixed integer numerators depend on B. -/
theorem natural_weighted :
    ∃ S : Finset ℚ, ∃ D : ℕ, 0 < D ∧ ∃ c : ↥S → ℤ, ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n → ∃ p : Circuit (↥S ⊕ Fin 4 × Fin n × Fin n × Fin n),
      (p.gates:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) ∧
      ∀ B : ℕ, ∀ v : Input n → ℕ, (∀ i, v i ≤ B) →
        (p.eval (Sum.elim (fun k => residue D (n^4*B^4) (c k))
          (fun i => (v i : ZMod (modulus D (n^4*B^4)))))).val = count v := by
  obtain ⟨N,H,W,b,r,U,rank,⟨E⟩⟩ := engine_exists ℚ
  obtain ⟨S,hS⟩ := palette E.fast
  obtain ⟨D,hD,c,hc⟩ := clear S
  obtain ⟨C,hC,hb⟩ := pack_power E
  refine ⟨S,D,hD,c,C,hC,fun n hn => ?_⟩
  obtain ⟨ℓ,hd,hcap,hp⟩ := hb n hn
  obtain ⟨p,hs,he⟩ := fixed_symbolic E hS hd hcap
  exact ⟨p,(Nat.cast_le.mpr hs).trans hp,fun B v hv =>
    exact_value he hD c hc v (count_le v B hv)⟩

end HC4.Modular
end
