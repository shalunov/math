import IUShaniFilter

open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

def OK : (n : ℕ) → P n → Prop
  | 0, _ => True
  | n + 1, p => Valid n (fun i => p i.castSucc) (p (Fin.last n))

abbrev Level (n : ℕ) := {p : P n // OK n p}

def Rel : (n : ℕ) → P n → P n → Prop
  | 0, _, _ => True
  | n + 1, p, q => range (lower n (fun i => p i.castSucc) (p (Fin.last n))) =
                    range (lower n (fun i => q i.castSucc) (q (Fin.last n)))

def Distinct : (n : ℕ) → P n → Prop
  | 0, _ => True
  | n + 1, p => Injective (lower n (fun i => p i.castSucc) (p (Fin.last n)))

private theorem matching {α : Type*} {x y : ℕ → α} (hx : Injective x) (hy : Injective y)
    (e : range x = range y) : ∃ σ : Equiv.Perm ℕ, ∀ i, x (σ i) = y i := by
  let u := (Equiv.ofInjective y hy).trans (Set.equivOfEq e.symm)
  exact ⟨u.trans (Equiv.ofInjective x hx).symm, fun i => Equiv.apply_ofInjective_symm hx (u i)⟩

private def cols (σ : Equiv.Perm ℕ) : Mat ≃ₜ Mat :=
  Homeomorph.piCongrRight fun _ : ℕ => (Homeomorph.piCongrLeft (Y := fun _ => Bool) σ).symm

theorem match_level {n : ℕ} {p q : P n} (hp : Distinct n p) (hq : Distinct n q)
    (e : Rel n p q) : ∃ t : Mat ≃ₜ Mat, ∀ b : Mat,
      range (lower n p b) = range (lower n q (t b)) := by
  cases n with
  | zero => exact ⟨.refl _, fun _ => rfl⟩
  | succ n =>
    simp only [Distinct, Rel] at hp hq e
    obtain ⟨σ, hσ⟩ := matching hp hq e
    refine ⟨cols σ, fun b => congrArg range (funext fun i => ?_)⟩
    ext z
    simp only [lower]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨σ.symm j, by change b i (σ (σ.symm j)) = true; simpa,
      by rw [← hσ, Equiv.apply_symm_apply]; exact h⟩,
      fun ⟨j, hj, h⟩ => ⟨σ j, hj, (hσ j).trans h⟩⟩

theorem valid_ok {n : ℕ} {p : P n} {a : Mat} (h : Valid n p a) : OK n p := by
  cases n with
  | zero => trivial
  | succ n => exact h.1

theorem distinct_meas (n : ℕ) : MeasurableSet {p : P n | Distinct n p} := by
  cases n with
  | zero => simp [Distinct]
  | succ n =>
    have hp : Measurable (fun p : P (n+1) => fun i : Fin n => p i.castSucc) :=
      .of_eval fun _ => measurable_pi_apply _
    have ha : Measurable (fun p : P (n+1) => p (Fin.last n)) := measurable_pi_apply _
    exact (Measurable.forall fun i => Measurable.forall fun j =>
      (lower_borel hp hp ha ha i j).imp (measurable_const (a := i = j))).setOf

theorem distinct_gen (n : ℕ) : ∀ᶠ p : P n in residual (P n), Distinct n p ∧ OK n p := by
  cases n with
  | zero => exact Eventually.of_forall fun _ => ⟨trivial, trivial⟩
  | succ n =>
    have h : ∀ᶠ p : P (n+1) in residual _, ∀ i, Good (p i) :=
      eventually_countable_forall.mpr fun i => proj_good (continuous_apply i) (isOpenMap_eval i)
    filter_upwards [h] with p hp
    have v := good_valid (n := n) (p := fun i => p i.castSucc)
      (fun i => hp i.castSucc) (hp (Fin.last n))
    exact ⟨fun {_ _} h => (hp (Fin.last n)).2.2 ((raw_eq v _ _).mp h), v⟩

end InvariantsUniversality.ShaniFilter
