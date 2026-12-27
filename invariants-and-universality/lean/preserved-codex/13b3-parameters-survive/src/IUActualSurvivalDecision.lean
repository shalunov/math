import IUActualSurvivalSyntax
import IUDecisions

/-!
# The public check-name and atomic-decision fragments from elementary schemes

All formulas are in the relative language. In particular the quantified
postfixed relations, deciding conditions and check-name graphs range over
the given transitive arena, with no generic parameter in any instance.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open IUActualGroundForcing
universe u

set_option maxHeartbeats 1200000
variable {I : Type} {C O R p a b F : Fn.{u} I}

theorem DP.checkValid (hc : DF C) (hf : DF F) :
    DP (I := I) (fun W v => CheckFormula.Valid W.X (C W v) (F W v)) := by
  unfold CheckFormula.Valid
  apply DP.ball hf
  apply DP.exM
  apply DP.exM
  have e := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have v := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  refine (e.up.up.eq (x.up.pair v)).and (DP.and ?_ ?_)
  · apply DP.ball x.up
    apply DP.exM
    exact ((DF.var (.inl (.inr 0))).pair (DF.var (.inr 0))).mem hf.up.up.up.up.up
  · apply DP.allM
    have z := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
    refine (z.mem v.up).iff ?_
    apply DP.bex x.up.up
    apply DP.exM
    refine (((DF.var (.inl (.inr 0))).pair (DF.var (.inr 0))).mem hf.up.up.up.up.up.up).and ?_
    apply DP.bex hc.up.up.up.up.up.up
    have w := DF.var.{u} (I := (((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
      (.inr 0)
    have t := DF.var.{u}
      (I := ((((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
    exact z.up.up.up.eq (w.up.pair t)

theorem DP.covers (hc : DF C) (ha : DF a) (hf : DF F) :
    DP (I := I) (fun W v => CheckFormula.Covers W.X (C W v) (a W v) (F W v)) := by
  unfold CheckFormula.Covers
  refine (DP.checkValid hc hf).and ?_
  apply DP.exM
  exact (ha.up.pair (DF.var (.inr 0))).mem hf.up

theorem DP.leastGraph (hc : DF C) (ha : DF a) (hf : DF F) :
    DP (I := I) (fun W v => CheckFormula.LeastGraph W.X (C W v) (a W v) (F W v)) := by
  unfold CheckFormula.LeastGraph
  refine (DP.covers hc ha hf).and ?_
  apply DP.allM
  have h := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  refine (DP.covers hc.up ha.up h).imp ?_
  apply DP.ball hf.up
  exact (DF.var (.inr 0)).mem h.up

theorem DP.flip (hf : DF F) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => CheckFormula.Flip W.X (F W v) (a W v) (b W v)) := by
  unfold CheckFormula.Flip
  apply DP.exM
  have v := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((ha.up.pair v).mem hf.up).and (hb.up.eq (v.pair ha.up))

theorem DP.firstCoord (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => ∃ y ∈ W.X, a W v = ZFSet.pair (b W v) y) := by
  apply DP.exM
  exact ha.up.eq (hb.up.pair (DF.var (I := I ⊕ Fin 1) (.inr 0)))

theorem DP.side (hc : DF C) (ho : DF O) (hr : DF R) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => EqFormula.Side W.X (C W v) (O W v) (R W v)
      (p W v) (a W v) (b W v)) := by
  unfold EqFormula.Side
  apply DP.allM
  apply DP.ball hc.up
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have r := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  refine ((x.up.pair r).mem ha.up.up).imp ?_
  apply DP.ball hc.up.up
  have q := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  refine ((q.pair hp.up.up.up).mem ho.up.up.up).imp (((q.pair r.up).mem ho.up.up.up).imp ?_)
  apply DP.ball hc.up.up.up
  have w := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  refine ((w.pair q.up).mem ho.up.up.up.up).imp ?_
  apply DP.bex hc.up.up.up.up
  apply DP.exM
  apply DP.bex hc.up.up.up.up.up.up
  have s := DF.var.{u} (I := ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
    (.inr 0)
  have t := DF.var.{u}
    (I := ((((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have o := ho.up.up.up.up.up.up.up
  exact ((s.up.up.pair w.up.up.up).mem o).and (((y.up.pair t).mem hb.up.up.up.up.up.up.up).and
    (((s.up.up.pair t).mem o).and ((s.up.up.pair (x.up.up.up.up.up.up.pair y.up)).mem
      hr.up.up.up.up.up.up.up)))

theorem DP.post (hc : DF C) (ho : DF O) (hr : DF R) :
    DP (I := I) (fun W v => EqFormula.Post W.X (C W v) (O W v) (R W v)) := by
  unfold EqFormula.Post
  apply DP.ball hc
  apply DP.allM
  apply DP.allM
  have p := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have a := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have b := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((p.pair (a.pair b)).mem hr.up.up.up).imp
    ((DP.side hc.up.up.up ho.up.up.up hr.up.up.up p a b).and
      (DP.side hc.up.up.up ho.up.up.up hr.up.up.up p b a))

theorem DP.forced (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => EqFormula.Forced W.X (C W v) (O W v) (p W v) (a W v)
      (b W v)) := by
  unfold EqFormula.Forced
  apply DP.exM
  have r := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (DP.post hc.up ho.up r).and ((hp.up.pair (ha.up.pair hb.up)).mem r)

theorem DP.certified (hc : DF C) (ho : DF O) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => EqFormula.Certified W.X (C W v) (O W v) (a W v) (b W v)) := by
  unfold EqFormula.Certified
  apply DP.bex hc
  apply DP.bex ha.up
  apply DP.bex ha.up.up
  have p := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up.up
  have x := (DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)).up
  have y := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact (hb.up.up.up.eq (p.pair (x.pair y))).and (DP.forced hc.up.up.up ho.up.up.up p x y)

theorem DP.witness (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => DecisionFormula.Witness W.X (C W v) (O W v) (p W v)
      (a W v) (b W v)) := by
  unfold DecisionFormula.Witness
  apply DP.exM
  apply DP.bex hc.up
  have x := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have r := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((x.pair r).mem hb.up.up).and (((hp.up.up.pair r).mem ho.up.up).and
    (DP.forced hc.up.up ho.up.up hp.up.up ha.up.up x))

theorem DP.noWitness (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => ∀ q ∈ C W v, ZFSet.pair q (p W v) ∈ O W v →
      ¬ DecisionFormula.Witness W.X (C W v) (O W v) q (a W v) (b W v)) := by
  apply DP.ball hc
  have q := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact ((q.pair hp.up).mem ho.up).imp (DP.witness hc.up ho.up q ha.up hb.up).neg

theorem DP.failure (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => DecisionFormula.Failure W.X (C W v) (O W v) (p W v)
      (a W v) (b W v)) := by
  unfold DecisionFormula.Failure
  apply DP.exM
  apply DP.bex hc.up
  have x := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have r := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((x.pair r).mem ha.up.up).and (((hp.up.up.pair r).mem ho.up.up).and
    (DP.noWitness hc.up.up ho.up.up hp.up.up x hb.up.up))

theorem DP.decideWitness (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => DecisionFormula.DecideWitness W.X (C W v) (O W v)
      (p W v) (a W v) (b W v)) :=
  (DP.witness hc ho hp ha hb).or (DP.noWitness hc ho hp ha hb)

theorem DP.decideEq (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => DecisionFormula.DecideEq W.X (C W v) (O W v)
      (p W v) (a W v) (b W v)) :=
  (DP.forced hc ho hp ha hb).or ((DP.failure hc ho hp ha hb).or (DP.failure hc ho hp hb ha))

theorem DP.member (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => DecisionFormula.Member W.X (C W v) (O W v)
      (p W v) (a W v) (b W v)) := by
  unfold DecisionFormula.Member
  apply DP.ball hc
  have q := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  refine ((q.pair hp.up).mem ho.up).imp ?_
  apply DP.bex hc.up
  have s := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  exact ((s.pair q.up).mem ho.up.up).and (DP.witness hc.up.up ho.up.up s ha.up.up hb.up.up)

variable {W : Arena.{u}}

/-- Instantiate the four actual check-name replacement formulas. -/
theorem Schemes.check (s : Schemes W) : CheckFragment W.X := by
  have x := DF.var.{u} (I := Fin 1 ⊕ Fin 2) (.inr 0)
  have y := DF.var.{u} (I := Fin 1 ⊕ Fin 2) (.inr 1)
  have p := DF.var.{u} (I := Fin 1 ⊕ Fin 2) (.inl 0)
  refine ⟨W.base, ?_, ?_, ?_, ?_⟩
  · intro C hC
    exact s.replace (I := Fin 1) (fun U v => CheckFormula.LeastGraph U.X (v 0).val)
      (DP.leastGraph p x y) ![⟨C,hC⟩]
  · intro F hF
    exact s.replace (I := Fin 1) (fun _ v a b => ZFSet.pair a b ∈ (v 0).val)
      ((x.pair y).mem p) ![⟨F,hF⟩]
  · intro F hF
    exact s.replace (I := Fin 1) (fun U v => CheckFormula.Flip U.X (v 0).val)
      (DP.flip p x y) ![⟨F,hF⟩]
  · exact s.replace (I := Fin 0) (fun U _ e a => ∃ v ∈ U.X, e = ZFSet.pair a v)
      (DP.firstCoord (DF.var (I := Fin 0 ⊕ Fin 2) (.inr 0))
        (DF.var (I := Fin 0 ⊕ Fin 2) (.inr 1))) Fin.elim0

/-- Separate exactly the certified triples. -/
theorem Schemes.equality (s : Schemes W) : EqFragment W.X := by
  refine ⟨s.check, ?_⟩
  intro C hC O hO A hA D hD
  exact s.separate (I := Fin 3) (fun U v =>
    EqFormula.Certified U.X (v 0).val (v 1).val (v 2).val)
    (DP.certified (DF.var (I := Fin 3 ⊕ Fin 1) (.inl 0)) (DF.var (I := Fin 3 ⊕ Fin 1) (.inl 1))
      (DF.var (I := Fin 3 ⊕ Fin 1) (.inl 2)) (DF.var (I := Fin 3 ⊕ Fin 1) (.inr 0)))
    ![⟨C,hC⟩,⟨O,hO⟩,⟨A,hA⟩] hD

/-- Both ground decision sets exist by separation before meeting the generic. -/
theorem Schemes.decision (s : Schemes W) : DecisionFragment W.X := by
  have c := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inl 0)
  have o := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inl 1)
  have a := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inl 2)
  have b := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inl 3)
  have p := DF.var.{u} (I := Fin 4 ⊕ Fin 1) (.inr 0)
  refine ⟨s.equality, ?_, ?_⟩
  · intro C hC O hO σ hσ τ hτ
    exact s.separate (I := Fin 4) (fun U v q =>
      DecisionFormula.DecideWitness U.X (v 0).val (v 1).val q (v 2).val (v 3).val)
      (DP.decideWitness c o p a b) ![⟨C,hC⟩,⟨O,hO⟩,⟨σ,hσ⟩,⟨τ,hτ⟩] hC
  · intro C hC O hO σ hσ τ hτ
    exact s.separate (I := Fin 4) (fun U v q =>
      DecisionFormula.DecideEq U.X (v 0).val (v 1).val q (v 2).val (v 3).val)
      (DP.decideEq c o p a b) ![⟨C,hC⟩,⟨O,hO⟩,⟨σ,hσ⟩,⟨τ,hτ⟩] hC

end IU.CardinalFoundation.Survival
