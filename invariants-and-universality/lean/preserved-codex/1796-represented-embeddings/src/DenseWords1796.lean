import LocalTables1796

/-! A common ground labelling of the finite real spans, with
a specified rational word for each integral word. -/
noncomputable section
namespace IU1796.WordHost
open Cardinal IU179 FixedCardinal FixedCardinal.SectionHost IU1796.Selector
open UniformSpace
universe u

def cast : (Label.{u} →₀ ℤ) →+ Vec.{u} :=
  Finsupp.mapRange.addMonoidHom (Int.castRingHom ℚ).toAddMonoidHom

theorem cast_single (i : Label.{u}) (n : ℤ) :
    cast (Finsupp.single i n) = Finsupp.single i (n : ℚ) := by
  simp [cast,Finsupp.mapRange_single]

def words (w : Free.{u}) : Vec.{u} := cast w.toAdd
theorem words_mul (w v : Free.{u}) : words (w*v) = words w + words v := map_add cast _ _
theorem words_inv (w : Free.{u}) : words w⁻¹ = -words w := map_neg cast _
theorem words_one : words (1 : Free.{u}) = 0 := map_zero cast

structure Frame (V : Field.{u}) (p : ℝ) where
  N : Point.{u} → Seminorm ℚ Vec.{u}
  law : ∀ z, midpoint p (N z)
  localValue : ∀ x, Stable (fun z => N z x)
  integral : ∀ z w, N z (words w) = ‖ev V z w.toAdd‖

theorem label_all {D : Type u} [Nonempty D] (c : #D ≤ fixedTheta)
    (h : GCH.{u}) : ∃ f : Label.{u} → (D →₀ ℝ), Function.Surjective f := by
  let cut (x : ℝ) : Set ℚ := {r | (r : ℝ) < x}
  have inj : Function.Injective cut := by
    intro x y eq
    apply le_antisymm
    · exact le_of_forall_rat_lt_imp_le fun r hr =>
        (show (r : ℝ) < y from (show r ∈ cut y from eq ▸ (show r ∈ cut x from hr))).le
    · exact le_of_forall_rat_lt_imp_le fun r hr =>
        (show (r : ℝ) < x from (show r ∈ cut x from eq.symm ▸ (show r ∈ cut y from hr))).le
  have r : lift.{u} #ℝ ≤ K.{u} := by
    refine (lift_le.mpr (mk_le_of_injective inj)).trans ?_
    rw [mk_set,Cardinal.mkRat,lift_power,lift_ofNat,lift_aleph0,h _ le_rfl]
    exact Order.succ_le_of_lt fixedK_uncountable
  have b : #(D →₀ ℝ) ≤ #Label.{u} := by
    rw [mk_finsupp_lift_of_infinite',lift_uzero,Label,IU1631.Color,mk_ord_toType]
    exact max_le (c.trans theta_lt.le) r
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp b
  exact ⟨_,Function.invFun_surjective f.injective⟩

variable {D : Type u}
abbrev DenseVec (D : Type u) := D →₀ ℝ
def comb (f : Label.{u} → DenseVec D) := Finsupp.linearCombination ℚ f

theorem rat_real (q : ℚ) (x : DenseVec D) : q • x = (q : ℝ) • x := by
  ext i
  simp [Finsupp.smul_apply,Rat.smul_def]

theorem word_eval (f : Label.{u} → DenseVec D) (V : Field.{u}) (z : Point.{u})
    (c : DenseVec D →+ V.E z)
    (h : ∀ i, V.v z i = c (f i)) (w : Free.{u}) :
    ev V z w.toAdd = c (comb f (words w)) := by
  change ev V z w.toAdd = c (comb f (cast w.toAdd))
  generalize w.toAdd = x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,ha,hb,map_add,map_add,map_add]
  | single i n =>
    rw [ev,Finsupp.liftAddHom_apply_single,zmultiplesHom_apply,h,cast_single,comb,
      Finsupp.linearCombination_single,Int.cast_smul_eq_zsmul,map_zsmul]

end IU1796.WordHost
