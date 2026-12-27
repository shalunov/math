import IntegralSpan1636

/-! A maximal quotient exponent is attained. Its witnessing
element retains that order on a nonzero Boolean piece, by testing
only the finitely many smaller positive integers. -/
noncomputable section
namespace IU.Model1636.Integral.Action
open Cardinal IU1631 IU1632 IU1645
open scoped Classical
variable {A M J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p q : A}
  {x y : M} {u v : Word J} {s : Permits A J}
  (R : Action A M) (g : J → M)

theorem maximum {n : ℕ} (hn : 0 < n) (hk : ∀ y : M, n • y = 0)
    (hx : R.seen g s x ≠ ⊤) :
    ∃ (U : Ultra A) (d : ℕ) (a : M), 1 < d ∧ addOrderOf (R.proj g s U a) = d ∧
      ∀ W : Ultra A, 0 < AddMonoid.exponent (R.fiber g s W) ∧ AddMonoid.exponent (R.fiber g s W) ≤ d := by
  have kill (U : Ultra A) (z : R.fiber g s U) : n • z = 0 := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (R.sub g s U) z
    rw [← map_nsmul,hk,map_zero]
  have bound (U : Ultra A) : AddMonoid.exponent (R.fiber g s U) ≤ n :=
    Nat.le_of_dvd hn (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr (kill U))
  obtain ⟨V,hv⟩ := Ultra.through (show ⊥ < (R.seen g s x)ᶜ from
    bot_lt_iff_ne_bot.mpr (fun e => hx (compl_eq_bot.mp e)))
  have hne := mt (R.projected g s V x).mp ((V.neg _).mp hv)
  have hvp : 1 < AddMonoid.exponent (R.fiber g s V) := by
    have e : AddMonoid.ExponentExists (R.fiber g s V) := ⟨n,hn,kill V⟩
    have hp := e.exponent_pos
    by_contra! h
    have he : AddMonoid.exponent (R.fiber g s V) = 1 := by omega
    have ht := AddMonoid.exponent_nsmul_eq_zero (R.proj g s V x)
    rw [he,one_smul] at ht
    exact hne ht
  let E (k : ℕ) := ∃ U : Ultra A, AddMonoid.exponent (R.fiber g s U) = k
  obtain ⟨U,hu⟩ := Nat.findGreatest_spec (P := E) (bound V) ⟨V,rfl⟩
  have hg (W : Ultra A) := Nat.le_findGreatest (P := E) (bound W) ⟨W,rfl⟩
  have e : AddMonoid.ExponentExists (R.fiber g s U) := ⟨n,hn,kill U⟩
  obtain ⟨z,hz⟩ := AddMonoid.exists_addOrderOf_eq_exponent e
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective (R.sub g s U) z
  exact ⟨U,_,a,hvp.trans_le (hg V),(congrArg addOrderOf ha).trans (hz.trans hu),fun W =>
    ⟨AddMonoid.ExponentExists.exponent_pos ⟨n,hn,kill W⟩,hg W⟩⟩

theorem open_piece {d : ℕ} {U : Ultra A} (hd : 1 < d)
    (he : addOrderOf (R.proj g s U x) = d)
    (hm : ∀ W : Ultra A, 0 < AddMonoid.exponent (R.fiber g s W) ∧ AddMonoid.exponent (R.fiber g s W) ≤ d) :
    ∃ p : A, ⊥ < p ∧ p ≤ R.seen g s (d • x) ∧
      ∀ W : Ultra A, W.holds p → addOrderOf (R.proj g s W x) = d ∧
        ∀ y : R.fiber g s W, d • y = 0 := by
  let bits (i : Fin d) := if i.val = 0 then ⊤ else (R.seen g s (i.val • x))ᶜ
  have hu : U.holds (R.seen g s (d • x)) := by
    apply (R.projected g s U _).mp
    rw [map_nsmul,← he,addOrderOf_nsmul_eq_zero]
  have ha : U.holds (⨅ i, bits i) := by
    apply U.finite
    intro i
    by_cases hi : i.val = 0
    · simp [bits,hi,U.top]
    simp only [bits,ite_eq_right hi]
    apply (U.neg _).mpr
    intro h
    have hv := (R.projected g s U _).mpr h
    rw [map_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero,he] at hv
    exact i.isLt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hv)
  have hpos := U.meet hu ha
  refine ⟨_,bot_lt_iff_ne_bot.mpr (fun e => U.bot (e ▸ hpos)),inf_le_left,fun W hw => ?_⟩
  have hv := (R.projected g s W _).mpr (W.up inf_le_left hw)
  rw [map_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero] at hv
  let m := addOrderOf (R.proj g s W x)
  have h0 : 0 < m := Nat.pos_of_dvd_of_pos hv (by omega)
  have hle : m ≤ d := Nat.le_of_dvd (by omega) hv
  have eq : m = d := by
    by_contra hn
    let i : Fin d := ⟨m,lt_of_le_of_ne hle hn⟩
    have hi : W.holds (bits i) := W.up (inf_le_right.trans (iInf_le _ i)) hw
    simp only [bits,i,ite_eq_right h0.ne'] at hi
    apply (W.neg _).mp hi
    apply (R.projected g s W _).mp
    rw [map_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  refine ⟨eq,fun y => ?_⟩
  have hd' : AddMonoid.exponent (R.fiber g s W) = d := by
    have hdiv := AddMonoid.addOrder_dvd_exponent (R.proj g s W x)
    exact (hm W).2.antisymm (eq.symm.trans_le (Nat.le_of_dvd (hm W).1 hdiv))
  rw [← hd']
  exact AddMonoid.exponent_nsmul_eq_zero _
end IU.Model1636.Integral.Action
