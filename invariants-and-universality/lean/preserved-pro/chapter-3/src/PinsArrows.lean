import ChangingHost
import JumpTransversal
import HostPower

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryPairs

universe u v
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

omit [StandardBorelSpace X] in
/-- The diagonal is used with the very same Borel homogeneous set. -/
theorem arrow_diagonal {Y : Type v} [MeasurableSpace Y] (E : Setoid Y) (F : Setoid X)
    (arr : BorelHostArrow E (hostPower F)) : BorelHostArrow E F := by
  intro col mc sym inv
  obtain ⟨H,mH,hom,f,mf,into,red⟩ := arr col mc sym inv
  let d (x : X) (_ : ℕ) := x
  have md : Measurable d := measurable_pi_iff.mpr fun _ => measurable_id
  exact ⟨H,mH,hom,f ∘ d,mf.comp md,fun x => into (d x),fun x y =>
    Iff.trans (show F.r x y ↔ (hostPower F).r (d x) (d y) from
      ⟨fun h _ => h,fun h => h 0⟩) (red _ _)⟩

/-- Corollary 3.5.3. No assumption on rank or number of classes is
    needed for the negative assertions. -/
theorem pins_arrows_negative (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (cls : Scott.Classifiable F)
    (bad : ¬ PrintedFirstJumpGroundPinned F) :
    ¬ BorelHostArrow (hostJump F) (hostPower F) ∧
    ¬ BorelHostArrow (hostJump F) F ∧
    ∀ {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y] (E : Setoid Y),
      MeasurableSet {p : Y × Y | E.r p.1 p.2} → Scott.Classifiable E → ¬ BorelHostArrow E F := by
  have h := no_classifiable_host (hostJump F) F (jump_borel F mF)
    (jump_classifiable F cls) mF bad
  exact ⟨fun a => h (arrow_diagonal _ _ a),h,fun E mE c => no_classifiable_host E F mE c mF bad⟩

variable (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (below : PrintedInjectiveFirstJumpReduction F) (many : ¬ Countable (Quotient F))

include mF below many

/-- Corollary 3.5.3, both equivalences. -/
theorem pins_arrows :
    (BorelHostArrow (hostJump F) (hostPower F) ↔ BorelHostArrow (hostJump F) F) ∧
    (BorelHostArrow (hostJump F) F ↔ PrintedFirstJumpGroundPinned F) := by
  have cls := jump_classifiable F (below_classifiable F below)
  have above := jump_above F below many
  have main := ar_host (hostJump F) F (jump_borel F mF) cls above mF below
  refine ⟨⟨arrow_diagonal _ _, fun h => ?_⟩,main⟩
  exact (ar_host (hostJump F) (hostPower F) (jump_borel F mF) cls above
    (power_borel F mF) (power_below F below)).mpr (power_pin F mF (main.mp h))

theorem pins_arrows_ordinary :
    (BorelHostArrow (hostJump F) (hostPower F) ↔ BorelHostArrow (hostJump F) F) ∧
    (BorelHostArrow (hostJump F) F ↔ PrintedFirstJumpLiteralPosetPinned F) :=
  ⟨(pins_arrows F mF below many).1,
    (pins_arrows F mF below many).2.trans printedFirstJumpBareGroundPinned_iff_literalPoset⟩

/-- Simultaneous assertion of 3.5.3. Index the tests and colors by naturals.
    The diagonal and the product reduction land in the same domain. -/
theorem pins_arrows_simultaneous (pin : PrintedFirstJumpGroundPinned F)
    (read : ℕ → PairApart (hostJump F) → ℕ)
    (mr : ∀ i, Measurable (read i))
    (inv : ∀ i (p q : PairApart (hostJump F)), (hostJump F).r p.val.1 q.val.1 →
      (hostJump F).r p.val.2 q.val.2 → read i p = read i q) :
    ∃ (H : Set (ℕ → X)) (f : (ℕ → X) → H) (d : X → H), MeasurableSet H ∧
      Measurable f ∧ (∀ a b, (hostPower F).r a b ↔ (hostJump F).r (f a).val (f b).val) ∧
      Measurable d ∧ (∀ a b, F.r a b ↔ (hostJump F).r (d a).val (d b).val) ∧
      ∀ i (a b c d : H) (ab : ¬(hostJump F).r a.val b.val) (cd : ¬(hostJump F).r c.val d.val),
        read i ⟨(a.val,b.val),ab⟩ = read i ⟨(c.val,d.val),cd⟩ := by
  have ord : OrderedHostArrow.{u,u,0,0} (hostJump F) (hostPower F) :=
    (ar_host_ordered (hostJump F) (hostPower F) (jump_borel F mF)
      (jump_classifiable F (below_classifiable F below)) (jump_above F below many)
      (power_borel F mF) (power_below F below)).mpr (power_pin F mF pin)
  obtain ⟨H,f,mH,_,mf,red,all⟩ := ord (I:=ℕ) (W:=fun _ => ℕ) read mr inv
  let diag (x : X) (_ : ℕ) := x
  have md : Measurable diag := measurable_pi_iff.mpr fun _ => measurable_id
  exact ⟨H,f,f ∘ diag,mH,mf,red,mf.comp md,fun a b =>
    Iff.trans (show F.r a b ↔ (hostPower F).r (diag a) (diag b) from
      ⟨fun h _ => h,fun h => h 0⟩) (red _ _),all⟩

#print axioms pins_arrows
#print axioms pins_arrows_ordinary
#print axioms pins_arrows_simultaneous
#print axioms pins_arrows_negative

end InvariantsUniversality.HomogeneousHost
