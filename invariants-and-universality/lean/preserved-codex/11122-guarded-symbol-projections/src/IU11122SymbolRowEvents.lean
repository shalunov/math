import IU11122SymbolGuard

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S Q J B π ρ α β δ d E H Y G M dflt K F : V.obj}
variable {x y z n q r t u v w f g a L U : V.obj}

/-- A ray in a raw row tests exactly one bit of the total decoder
when the queried object belongs to Q. -/
theorem obs_symbol_bit (ch : RealChart V d S α β E H) (Q π ρ n q : V.obj) :
    Observed V S β (fun x =>
      V.mem q Q ∧ V.mem (addr V π ρ V.one n q) (V.app H x)) :=
  obs_and ch.2.2.2.1.1 (obs_const ch.2.2.2.1.1 _)
    (pull_observed ch.2.2.2.2.2 (obs_ray ch.2.2.1 _))

/-- At a fixed internal n the raw subsets form a single measurable map
into the cylinder space on P(Q). No validity check is needed yet. -/
theorem raw_symbol_graph (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (rb : Rays V (V.power Q) δ) (mn : V.mem n V.omega) :
    ∃ L, Meas V.toSets S β (V.power Q) δ L ∧
      ∀ x, V.mem x S → SymbolRow V Q π ρ H n x (V.app L x) := by
  obtain ⟨r,rel⟩ := V.relate S (V.power Q)
    (push Q (push π (push ρ (push H (push V.one (V.env n))))))
    (fun s => RowFormula V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (dRowFormula V 5 6 7 8 9 10 0 1)
  change V.Rel S (V.power Q) r (RowFormula V Q π ρ H V.one n) at rel
  obtain ⟨L,ml,sel⟩ := select rel (by
    intro x mx
    obtain ⟨u,row,_⟩ := symbol_row_exists sl ch mn mx
    have sub : V.sub u Q := fun q mq => ((row q).mp mq).1
    exact ⟨u,(V.laws.power_spec _ _).mpr sub,(row_formula_iff sl ch mn mx).mpr row⟩)
  have read (x) (mx : V.mem x S) := (row_formula_iff sl ch mn mx).mp (sel x mx)
  refine ⟨L,ray_meas ch.2.2.2.1.1 rb ml ?_,read⟩
  exact fun q => obs_congr (obs_symbol_bit ch Q π ρ n q) (fun x mx => (read x mx q).symm)

/-- This tests one decoded row on all of S. In particular it does not
ask whether the full decoded word is a code of a typed pair. -/
def GoodSymbol (V : ZFCModel.{0}) (Q π ρ H n x : V.obj) :=
  ∃ u, SymbolRow V Q π ρ H n x u ∧ SignedCut V u

theorem good_symbol_iff (row : SymbolRow V Q π ρ H n x u) :
    GoodSymbol V Q π ρ H n x ↔ SignedCut V u := by
  constructor
  · rintro ⟨v,other,cut⟩
    rw [symbol_row_unique row other]
    exact cut
  exact fun cut => ⟨_,row,cut⟩

theorem obs_good_symbol (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (mn : V.mem n V.omega) :
    Observed V S β (GoodSymbol V Q π ρ H n) := by
  obtain ⟨δ,rb⟩ := signed_borel V (V.power Q)
  obtain ⟨L,ml,read⟩ := raw_symbol_graph sl ch rb mn
  exact obs_congr (pull_observed ml (obs_signed_guard sl rb))
    (fun x mx => (good_symbol_iff (read x mx)).symm)

end
end IU11122
