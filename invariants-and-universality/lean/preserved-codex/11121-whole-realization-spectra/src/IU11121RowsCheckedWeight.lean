import IU11121RowsCountableFusion
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem credit_after_check (sc : Scale V.toSets Φ N) {k n : Iℕ V}
    (cr : Creature V.toSets κ Φ N k.val (n+1).val g P)
    (check : Check V.toSets κ N k.val g h)
    (sp : Space V (arity V.toSets κ N k.val) F) (bf : FiniteSet V b) (bp : 0 < number V b)
    (ts : TicketSet V P b X) :
    ∃ c : Iℕ V, LocalCredit V κ Φ N g P X k (residualNorm k n κ) c ∧
      maskFactor k * weightBelow V X h ≤ c + 2*(number V F * number V b) := by
  cases κ with
  | random =>
    rw [check.2.2.1 rfl,← (cr.2.2.2.2.2.1 rfl).2]
    exact absolute_credit sc cr sp bf bp ts
  | star =>
    by_cases big : number V F * number V b ≤ maskFactor k * weightBelow V X h
    · obtain ⟨s,Q,cs,_,gs,qp,read,gain,stable⟩ := star_refinement sc cr check sp bf bp ts big
      obtain ⟨r,de⟩ := internal_gap (ge_one (exp_pos (two_positive V) (maskLimit k)))
      change maskFactor k = 1 + r at de
      have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
      have cap := weight_bound (finite_num V (arity_number sc .star k.num)) sp bf
        (ticket_sub ts pf) cs.2.2.1
      refine ⟨r * weightBelow V X s,.inr ⟨s,Q,cs,gs,qp,read,?_⟩,?_⟩
      · intro u test
        apply le_of_add_le_add_right (a:=weightBelow V X s)
        exact (show r * weightBelow V X s + weightBelow V X s = maskFactor k * weightBelow V X s
          by rw [de];ring).le.trans (stable _ test).1
      refine (mul_le_mul_of_nonneg_left gain (ProductSpace.N.nonneg (maskFactor k))).trans ?_
      rw [de,add_mul,one_mul,add_comm]
      exact add_le_add_right (cap.trans ((le_add_of_nonneg_right
        (a:=number V F * number V b) (ProductSpace.N.nonneg (number V F * number V b))).trans_eq
        (by ring))) _
    refine ⟨0,.inl rfl,?_⟩
    rw [zero_add]
    exact (le_of_not_ge big).trans ((le_add_of_nonneg_right
      (a:=number V F * number V b) (ProductSpace.N.nonneg (number V F * number V b))).trans_eq
      (by ring))

theorem trim_children (std : StandardApp V) (mf : V.Map f T V.omega) (h k : V.obj) :
    ∃ u, V.Map u T V.omega ∧
      ∀ v, V.mem v T → (V.sub h (V.app v k) → V.app u v = V.app f v) ∧
        (¬V.sub h (V.app v k) → V.app u v = V.empty) := by
  obtain ⟨R,rr⟩ := V.relate T V.omega (push h (push k (V.env f)))
    (fun z => (V.sub (z 2) (V.app (z 0) (z 3)) → z 1 = V.app (z 4) (z 0)) ∧
      (¬V.sub (z 2) (V.app (z 0) (z 3)) → z 1 = V.empty)) (by solveTree11121 std)
  obtain ⟨u,mu,ev⟩ := select rr (by
    intro v mv
    by_cases l : V.sub h (V.app v k)
    · exact ⟨_,(mf.2 _ mv).1,fun _ => rfl,fun hl => (hl l).elim⟩
    exact ⟨_,V.laws.infinity.1.1,fun hl => (l hl).elim,fun _ => rfl⟩)
  exact ⟨u,mu,ev⟩

end
end IU11121.Spectra.FreshRows
