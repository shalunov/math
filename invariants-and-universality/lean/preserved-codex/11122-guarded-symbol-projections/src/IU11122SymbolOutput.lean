import IU11122SymbolRowEvents

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S Q J B π ρ α β δ d E H Y G M dflt K F : V.obj}
variable {x y z n q r t u v w f g a L U : V.obj}

/-- The relation used for selection tests membership of the row
in the actual set S. On the given carrier this is exactly SignedCut. -/
def SymbolOutputRule (V : ZFCModel.{0}) (S Q π ρ H tag dflt n x y : V.obj) :=
  ∃ u, RowFormula V Q π ρ H tag n x u ∧
    (V.mem u S → y = u) ∧ (¬ V.mem u S → y = dflt)

theorem dSymbolOutputRule (V : ZFCModel.{0}) (S Q π ρ H tag dflt n x y : Nat) :
    V.D (fun s => SymbolOutputRule V (s S) (s Q) (s π) (s ρ) (s H)
      (s tag) (s dflt) (s n) (s x) (s y)) := by
  unfold SymbolOutputRule
  apply D.some
  exact (dRowFormula V (Q+1) (π+1) (ρ+1) (H+1) (tag+1) (n+1) (x+1) 0).both
    (((D.atom V 0 (S+1)).imp (D.equal V (y+1) 0)).both
      ((D.atom V 0 (S+1)).neg.imp (D.equal V (y+1) (dflt+1))))

theorem symbol_output_value (sl : Slots V J Q B π ρ)
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (ch : RealChart V d S α β E H)
    (mn : V.mem n V.omega) (mx : V.mem x S)
    (rule : SymbolOutputRule V S Q π ρ H V.one dflt n x y)
    (row : SymbolRow V Q π ρ H n x u) :
    (SignedCut V u → y = u) ∧ (¬ SignedCut V u → y = dflt) := by
  obtain ⟨v,form,yes,no⟩ := rule
  obtain rfl := symbol_row_unique row ((row_formula_iff sl ch mn mx).mp form)
  exact ⟨fun cut => yes ((hs _).mpr cut),fun bad => no (fun m => bad ((hs _).mp m))⟩

/-- Existence of a total graph for each index before simultaneous choice. -/
theorem symbol_output_graph (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (md : V.mem dflt S) (mn : V.mem n V.omega) :
    ∃ f, V.Map f S S ∧ ∀ x, V.mem x S → SymbolOutputRule V S Q π ρ H V.one dflt n x (V.app f x) := by
  obtain ⟨r,rel⟩ := V.relate S S
    (push S (push Q (push π (push ρ (push H (push V.one (push dflt (V.env n))))))))
    (fun s => SymbolOutputRule V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (dSymbolOutputRule V 5 6 7 8 9 10 11 12 0 1)
  change V.Rel S S r (SymbolOutputRule V S Q π ρ H V.one dflt n) at rel
  apply select rel
  intro x mx
  obtain ⟨u,row,_⟩ := symbol_row_exists sl ch mn mx
  have form := (row_formula_iff sl ch mn mx).mpr row
  by_cases mu : V.mem u S
  · exact ⟨u,mu,u,form,fun _ => rfl,fun bad => (bad mu).elim⟩
  exact ⟨dflt,md,u,form,fun good => (mu good).elim,fun _ => rfl⟩

/-- A target rational ray pulls back to a guarded bit or, on the
complement of the guard, a fixed truth value at the default. -/
theorem symbol_output_meas (sl : Slots V J Q B π ρ)
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (ch : RealChart V d S α β E H)
    (mn : V.mem n V.omega) (mf : V.Map f S S)
    (rule : ∀ x, V.mem x S → SymbolOutputRule V S Q π ρ H V.one dflt n x (V.app f x)) :
    Meas V.toSets S β S β f := by
  have rb := ch.2.2.2.1
  have ok := obs_good_symbol sl ch mn
  apply ray_meas rb.1 rb mf
  intro q
  have test := obs_or rb.1 (obs_and rb.1 ok (obs_symbol_bit ch Q π ρ n q))
    (obs_and rb.1 (obs_not rb.1 ok) (obs_const rb.1 (V.mem q dflt)))
  refine obs_congr test ?_
  intro x mx
  obtain ⟨u,row,_⟩ := symbol_row_exists sl ch mn mx
  obtain ⟨yes,no⟩ := symbol_output_value sl hs ch mn mx (rule x mx) row
  rw [good_symbol_iff row,← row q]
  by_cases valid : SignedCut V u
  · rw [yes valid]
    tauto
  rw [no valid]
  tauto

end
end IU11122
