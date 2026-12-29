import RR.ModelAtoms
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

/-- The comparison at the atom can be evaluated at its exact depth. -/
theorem atom_upper {i : N M} (y : BoundAt (record (rational w)) i 0 b t) :
    stretch (credit (rational w) i (lo w)) t ≤
      plus (stretch (debt (rational w) i (lo w)) t) (stretch b (lo w)) := by
  obtain ⟨n,h⟩ := (upper_at (rational_brackets w) i b t).mp y
  obtain ⟨u,v⟩ := bracket_order (rational_brackets w) i (lo w) n
  have e := stretch_lt (lo w) h
  rw [stretch_add,stretch_swap _ t,stretch_swap _ t,stretch_swap b] at e
  apply cancel_stretch (n:=n)
  rw [stretch_add,stretch_swap _ t,stretch_swap _ t]
  exact ll (stretch_mono _ u) (ll (.inr e) (monoL _ (stretch_mono _ v)))

theorem atom_eval (w k : N M) : rational w (cp k (lo w)) = cp (atom w k) (atom w k) := by
  simp only [rational,lo_cp,hi_cp,ite_true]

theorem credit_gap (c : Close f w j₀) (i n : N M) :
    stretch (stretch (credit f i n) (lo w)) j₀ ≤
      plus (stretch (stretch (credit (rational w) i (lo w)) n) j₀)
        (pow (plus (plus (plus n (lo w)) (lo i)) (Chart.exponent i))) ∧
    stretch (debt (rational w) i (lo w)) n ≤ stretch (debt f i n) (lo w) := by
  have a := stretch_mono (Chart.exponent i) (c.2 (lo i) n).1
  have b := stretch_mono (Chart.exponent i) (c.2 (lo i) n).2
  rw [stretch_swap _ n,stretch_swap _ (lo w)] at a
  rw [stretch_add,stretch_swap _ j₀,stretch_swap _ j₀,stretch_swap _ (lo w),stretch_swap _ n,
    pow,← stretch_assoc 1] at b
  have u : atom w (lo i) = numerator w (lo i) := ite_eq_left (c.1 _)
  simp only [credit,debt,atom_eval,lo_cp,hi_cp,u,stretch_add,
    stretch_swap (lo (hi i)) (lo w) n,stretch_swap (lo (hi (hi i))) (lo w) n]
  split <;> simp only [zero_stretch]
  · rw [add_assoc,comm (stretch (stretch (stretch (lo (hi i)) _ ) _) _),← add_assoc]
    exact ⟨monoL _ b,refl _⟩
  exact ⟨leP _ _,monoL _ a⟩

end RR.Internal.Energy
