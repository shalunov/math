import IU1712RosterBudget
/-! Ordinary extensions with both the public graph predicates and the
original §17.1.2 roster witnesses, on exactly the same filters. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Uniform
variable {M D L V T E J₀ J₁ a s v O : ZFSet.{u}}
variable {P Q : InternalForcing M} {G : Set P.Conditions} {H : Set Q.Conditions}

structure Rosters (B : GroundZF M) (P : InternalForcing M) (G : Set P.Conditions)
    (L v : ZFSet.{u}) : Prop where
  ordinary : RosterMinimum B P G .ordinary L {∅}
  forest : RosterMinimum B P G .forest L {∅}
  valency : RosterMinimum B P G .valency L v

theorem rosters {B : GroundZF M} (ac : ∀ X ∈ M, Indexed M X) (g : Generic P G)
    (t : Target M a L) (m : VerifiedAt B P G a D L V s v)
    (vm : v ∈ extension P G) (iv : Initial (extension P G) v) : Rosters B P G L v := by
  obtain ⟨O,om,d,_⟩ := t.gap
  have inc := ground_subset_extension P (B.basic.checkFragment P) g
  have omegaN : omega ∈ extension P G := inc (digits_omega d ▸ om)
  have one := one_lt t
  have oneN := inc (P.down t.bound one)
  have io : Initial (extension P G) {∅} := initial_one t.singular.1.1.1 one
  exact ⟨roster_minimum B ac g t.bound omegaN oneN io .ordinary m.ordinary.1,
    roster_minimum B ac g t.bound omegaN oneN io .forest m.forest.1,
    roster_minimum B ac g t.bound omegaN vm iv .valency m.valency.1⟩

/-- All witnesses refer to one ground, one sequence and the same two
ordinary generic extensions. The size s is an internal successor in
each of the three models. -/
def OrdinaryPair (B : GroundZF M) (h : Hyp M D L) (b : V ∈ M)
    (left : Table M D L V ∅ T E J₀) (right : Table M D L V D T E J₁)
    (a O : ZFSet.{u}) (P Q : InternalForcing M) (G : Set P.Conditions) (H : Set Q.Conditions) :=
  Realized B h b left O P G ∧ Realized B h b right O Q H ∧
  ∃ s ∈ M, Comparison B P Q G H a D L V s ∧
    GraphOperations B P G L {∅} ∧ GraphOperations B Q H L s ∧
    Rosters B P G L {∅} ∧ Rosters B Q H L s

theorem assemble {B : GroundZF M} (z : Collect.CollectionZF M) (ac : ∀ X ∈ M, Indexed M X)
    (t : Target M a L) {h : Hyp M D L} {b : V ∈ M}
    {left : Table M D L V ∅ T E J₀} {right : Table M D L V D T E J₁}
    (inf : ¬ FiniteOrdinal D)
    (l : Realized B h b left O P G) (r : Realized B h b right O Q H) :
    OrdinaryPair B h b left right a O P Q G H := by
  have ht := Continuum.height P B z
  have al := (t.setup (ground_space P B) h.gch).1
  have one := one_lt t
  obtain ⟨_,_,s,sm,m,x,y⟩ := joint_of_realized z ac ht t.enumeration al one inf l r
  have o := ground_subset_extension P (B.basic.checkFragment P) l.1 (P.down t.bound one)
  have v := ground_subset_extension Q (B.basic.checkFragment Q) r.1 sm
  exact ⟨l,r,_,sm,m,x,y,rosters ac l.1 t m.continued o (initial_one t.singular.1.1.1 one),
    rosters ac r.1 t m.stopped v m.stopped.successor.2.1⟩

end IU1712.Pairing
end
