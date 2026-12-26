import IU633Rectangles
open IU16410 IU823FO IU633FO
universe u

#check @IU633FO.printed_rectangles_6_3_3
#check @IU633FO.interval_recipient
#check @IU633FO.one_row
#check @IU633FO.quotient_iff
#check @IU633FO.quotient_exists
#check @IU633FO.chanAD
#check @IU633FO.TailGame.squareAD
#check @IU633FO.PerfectGame.perfectSet
#check @IU633FO.noCoverAD
#check @IU633FO.arithmetic
#check @IU633.M.joint
#check @IU633.M.decode
#check @IU633.M.compare_vec
#check @IU633.M.comparisons
#print IU633.M.rectangles
#print IU633.M.retained
#print IU633.M.partition
#print IU633.M.quotient
#print IU633.M.full
#print IU823FO.AD

variable {M : Model.{u}} {K Q A : M.obj}
example : (model M).limit M.omega ∧
    (∀ n, M.mem n M.omega → ¬ (model M).limit n) ∧
    (1 : N M).v = (model M).up M.empty M.empty :=
  ⟨omegaLimit M,omegaFirst M,oneEq M⟩

example (ad : AD M) (q : (model M).quotient M.omega M.empty (M.pair M.empty M.empty) Q)
    (k : (model M).ordinal K) (o : M.mem M.omega K)
    (c : ∀ a, M.mem a K → ¬ (model M).full K a)
    (h : (model M).full ((model M).prod Q K) A) :
    (∃ F U, (model M).count M.omega F ∧
      (∀ z, M.mem z F → ∃ R B, z = M.ordered R B ∧ (model M).full Q R ∧
        M.sub B K ∧ M.sub (cart M R B) A) ∧
      (∀ t, M.mem t U ↔ ∃ R B, M.mem (M.ordered R B) F ∧ M.mem t B) ∧
      (model M).full K U) ∧
    (¬ (model M).omegaCofinal M.omega K → ∃ R B, (model M).full Q R ∧
      (model M).full K B ∧ M.sub (cart M R B) A) ∧
    ((model M).omegaCofinal M.omega K → ∀ P, (model M).partition M.omega K P →
      ∃ T, (model M).full K T ∧ ∀ i, M.mem i P → (∃ t, M.mem t T ∧ M.mem t i) →
        ∃ R, (model M).full Q R ∧ ∀ x t, M.mem x R → M.mem t T → M.mem t i →
          M.mem (M.ordered x t) A) := by
  rw [← oneEq M] at q
  exact printed_rectangles_6_3_3 ad q k o c h

/-- The interval conclusion also holds without assuming countable cofinality. -/
theorem IU633FO.any_partition (ad : AD M)
    (q : (model M).quotient M.omega M.empty (1 : N M).v Q)
    (k : (model M).ordinal K) (o : M.mem M.omega K)
    (c : ∀ a, M.mem a K → ¬ (model M).full K a)
    (h : (model M).full ((model M).prod Q K) A)
    (P : M.obj) (p : (model M).partition M.omega K P) :
    ∃ T, (model M).retained Q K A P T := by
  have z := printed_rectangles_6_3_3 ad q k o c h
  by_cases cf : (model M).omegaCofinal M.omega K
  · exact z.2.2 cf P p
  obtain ⟨R,B,r,b,l⟩ := z.2.1 cf
  exact ⟨B,b,fun _ _ _ => ⟨R,r,fun x t hx ht _ =>
    l _ ((cart_spec (M:=M) _ _ _).mpr ⟨x,t,rfl,hx,ht⟩)⟩⟩
#print axioms IU633FO.any_partition
