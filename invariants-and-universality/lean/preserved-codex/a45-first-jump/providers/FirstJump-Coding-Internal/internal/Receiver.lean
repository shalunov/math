import FirstJump.Coding.Internal
open IU16410 IU823FO IU821FO
open FirstJump.Coding.Internal
noncomputable section
namespace FirstJump.Coding.Internal.Receiver
universe u
variable {M : Model.{u}} {H : N M → Real M → N M → Fn M}

/-- Client exposing the exact hypotheses needed from the majorant construction. -/
theorem from_grid
    (internal : ∀ {Γ : Type u} {A : Ctx M Γ} {I J X}, Num A I → RV A X → Num A J →
      FnV A (fun z => H (I z) (X z) (J z)))
    (box : ∀ n x q i, i < pow q → H n x q i ≤ pow q)
    (mean : ∀ n x, Later fun q =>
      stretch (RR.Internal.Rounding.accum (H n x q) (pow q)) n ≤ mass q)
    (weak : ∀ n y z k, ∃ m, ∀ x, Agree x y m → Later fun q =>
      stretch (RR.Internal.Rounding.distance
        (dotp q (H n z q) (H n x q)) (dotp q (H n z q) (H n y q))) k ≤ volume q) :
    Clock (plan H) ∧
    (∃ b : Real M, ∀ x, TLe b x → ∀ R,
      IU823FO.degree (v (plan H) x R) = IU823FO.degree (join x R)) ∧
    (∀ d n, Later fun q => ∀ x r t, stretch (normOne q (positive H d n q x r t)
      (negative H d n q x r t)) d ≤ stretch (mass q) (width (plan H) d)) ∧
    ∀ n p m, p < m → Later fun q =>
      stretch (tailCost H n p m q) p ≤ ev (stretch (mass q) (pos (plan H) m)) := by
  have h : Majorant H := ⟨internal,box,mean,weak⟩
  exact ⟨clock h.internal,(coding h).2.1,signed_bound h,fun n _ _ l => summable h n l⟩

#print axioms from_grid
#check @from_grid
#check @FirstJump.Coding.Internal.coding
#check @FirstJump.Coding.Internal.degree
#check @FirstJump.Coding.Internal.marker
#check @FirstJump.Coding.Internal.join_le_v
#check @FirstJump.Coding.Internal.finite_range
#check @FirstJump.Coding.Internal.stage_local
#check @FirstJump.Coding.Internal.limit_local
#check @FirstJump.Coding.Internal.agree_limit
#check @FirstJump.Coding.Internal.vd_next
#check @FirstJump.Coding.Internal.settled
#check @FirstJump.Coding.Internal.hist_look
#check @FirstJump.Coding.Internal.schedule_clock
#check @FirstJump.Coding.Internal.uniform
#check @FirstJump.Coding.Internal.uniform_draw
#check @FirstJump.Coding.Internal.prefix_fixed
#check @FirstJump.Coding.Internal.conditional_mass
#check @FirstJump.Coding.Internal.signed
#check @FirstJump.Coding.Internal.signed_conditional
#check @FirstJump.Coding.Internal.depends_past
#check @FirstJump.Coding.Internal.conditioned
#check @FirstJump.Coding.Internal.conditioned_le
#check @FirstJump.Coding.Internal.weak_rows
#check @FirstJump.Coding.Internal.weak_cross
#check @FirstJump.Coding.Internal.choose_list
#check @FirstJump.Coding.Internal.chosen_spec
#check @FirstJump.Coding.Internal.mean_rows
#check @FirstJump.Coding.Internal.state_drift
#check @FirstJump.Coding.Internal.drift_bound
#check @FirstJump.Coding.Internal.signed_bound
#check @FirstJump.Coding.Internal.summable
#print axioms FirstJump.Coding.Internal.coding
#print axioms FirstJump.Coding.Internal.signed_conditional
end FirstJump.Coding.Internal.Receiver
