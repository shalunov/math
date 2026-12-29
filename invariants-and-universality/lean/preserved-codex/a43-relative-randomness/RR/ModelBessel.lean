import RR.ModelHalfEnergy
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

theorem has_code (p : LocalPred M P) (s : ∀ z, P z → Level n z) :
    ∃ t, P = Mask t := by
  obtain ⟨m,b⟩ := (finite_level p s).bounded
  let f := fun w => if P w then (1:N M) else 0
  have g : Inside f := graph_exists (Num.cond (p (Num.norm (V.root _)))
    (Num.const _) (Num.const _))
  refine ⟨tab m f,?_⟩
  funext w
  apply propext
  rw [Mask,lo_tab]
  by_cases l : w < m
  · rw [look_tab g l]
    by_cases h : P w <;> simp [l,h,f,nz]
  exact iff_of_false (fun e => l (b _ e)) (fun e => l e.1)

def AllRows (n : N M) :=
  ∀ t, (∀ w, Mask t w → Level n w) → BudgetRow (Mask t) n

theorem rowsD (a : Num A i) : D A (fun z => AllRows (i z)) := by
  apply D.allN
  let t := Num.norm (V.last A)
  let w := Num.norm (V.last A.up)
  have h := maskD t.up w
  have y := countD (A:=A.up) (P:=fun z => Mask (asN M z.2)) h
  apply D.imp (D.allN (h.imp (levelD a.up.up w)))
  apply Num.le _ (stretchD y a.up)
  apply Num.add (timesD y y)
  apply accum_param a.up
  exact termD (A:=A.up.up) (U:=fun z => Mask (asN M z.1.2)) (maskD t.up.up (Num.norm (V.last _))) w

theorem from_mask (u : AllRows n) (p : LocalPred M P) (s : ∀ z, P z → Level n z) :
    BudgetRow P n := by
  obtain ⟨t,rfl⟩ := has_code p s
  exact u _ s

theorem at_most_one (l : x ≤ (1:N M)) : square x ≤ x := by
  rcases l with rfl|h
  · rw [square,unit_times]
    exact refl _
  rw [anti ((ltS (b:=0)).mp h) (zle _),square,times_zero]
  exact refl _

theorem all_rows (n : N M) : AllRows n := by
  apply D.ind (r:=AllRows) (rowsD (Num.norm (V.root M))) _ _ n
  · intro t h
    have p : LocalPred M (Mask t) := fun w => maskD (Num.const t) w
    have l := (finite_level p h).subset (level_count 0) h
    rw [pow,stretch_zero] at l
    rw [BudgetRow,accum_zero (term_in p),p0,stretch_zero]
    exact at_most_one l
  intro n ih t h
  have p : LocalPred M (Mask t) := fun w => maskD (Num.const t) w
  exact combine_halves p h (from_mask ih (halfD p _ _) (fun _ q => q.1))
    (from_mask ih (halfD p _ _) (fun _ q => q.1))

/-- Bessel's inequality on the model's binary cube. Retain the constant
coefficient as well as all first-order coefficients. The common
denominator is 2^(2h). -/
theorem bessel {C : N M → N M → Prop} (v : SeqDef M C)
    (s : ∀ i w, C i w → Level h w) (a : N M) :
    plus (square (rowCount C a)) (accum (fun k => square (coefficient C a k)) h) ≤
      stretch (rowCount C a) h :=
  from_mask (all_rows _) (v.row _) (s _)

end RR.Internal.Energy
