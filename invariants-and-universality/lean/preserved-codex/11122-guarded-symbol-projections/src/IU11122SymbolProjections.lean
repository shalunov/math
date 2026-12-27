import IU11122ProjectionRoster

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S Q J B π ρ α β δ d E H Y G M dflt K F : V.obj}
variable {x y z n q r t u v w f g a L U : V.obj}

/-- Borel validity and exact pointwise output, including at words
outside Y. Only the identification with the old pair reader uses Y. -/
structure SymbolValues (V : ZFCModel.{0}) (S β Q π ρ H Y M dflt n f : V.obj) : Prop where
  guard : Observed V S β (GoodSymbol V Q π ρ H n)
  row : ∀ x, V.mem x S → ∃! u, SymbolRow V Q π ρ H n x u ∧
    (SignedCut V u → V.app f x = u) ∧ (¬ SignedCut V u → V.app f x = dflt)
  typed : ∀ x, V.mem x S → V.mem (V.app H x) Y →
    GoodSymbol V Q π ρ H n x ∧ V.app f x = V.app (V.app M (V.app H x)) n

/-- A single internally indexed family of total Borel symbol projections
for every supplied signed default. -/
theorem symbol_projections (sl : Slots V J Q B π ρ)
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (ch : RealChart V d S α β E H)
    (rd : PairReader V S π ρ Y G M) (hdefault : V.mem dflt S) :
    ∃ K F, (∀ f, V.mem f K ↔ V.Map f S S) ∧ V.Map F V.omega K ∧
      ∀ n, V.mem n V.omega →
        Meas V.toSets S β S β (V.app F n) ∧
        SymbolValues V S β Q π ρ H Y M dflt n (V.app F n) := by
  obtain ⟨K,F,hk,mF,rules⟩ := projection_roster sl ch hdefault
  refine ⟨K,F,hk,mF,?_⟩
  intro n mn
  have mf := (hk _).mp (mF.2 _ mn).1
  have rule := rules n mn
  refine ⟨symbol_output_meas sl hs ch mn mf rule,obs_good_symbol sl ch mn,?_,?_⟩
  · intro x mx
    obtain ⟨u,row,uniq⟩ := symbol_row_exists sl ch mn mx
    exact ⟨u,⟨row,symbol_output_value sl hs ch mn mx (rule x mx) row⟩,
      fun v h => uniq v h.1⟩
  intro x mx ty
  exact symbol_projection_readback sl hs ch rd mn mx (rule x mx) ty

/-- The signed zero obtained from the checked inverse at one half. -/
theorem projection_zero (hs : ∀ z, V.mem z S ↔ SignedCut V z) :
    ∃ z, V.mem z S ∧ ZeroCut V z := by
  obtain ⟨I,a,hi,ma,half⟩ := make_interval V
  obtain ⟨z,ps⟩ := make_psi V a
  exact ⟨z,(hs z).mpr (psi_signed (normalized_interval hi ma) ps),half_zero half ps⟩

theorem zero_symbol_projections (sl : Slots V J Q B π ρ)
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (ch : RealChart V d S α β E H)
    (rd : PairReader V S π ρ Y G M) :
    ∃ dflt K F, V.mem dflt S ∧ ZeroCut V dflt ∧
      (∀ f, V.mem f K ↔ V.Map f S S) ∧ V.Map F V.omega K ∧
      ∀ n, V.mem n V.omega →
        Meas V.toSets S β S β (V.app F n) ∧
        SymbolValues V S β Q π ρ H Y M dflt n (V.app F n) := by
  obtain ⟨z,mz,hz⟩ := projection_zero hs
  obtain ⟨K,F,hk,mF,rows⟩ := symbol_projections sl hs ch rd mz
  exact ⟨z,K,F,mz,hz,hk,mF,rows⟩

/-- A CodeFor certificate from RealCoordinates recovers the literal
nth entry of its roster. -/
theorem projection_on_code {e l : V.obj} (mx : V.mem x S)
    (vals : SymbolValues V S β Q π ρ H Y M dflt n f)
    (code : CodeFor V E H Y G M e l x) :
    V.app f x = V.app l n := by
  rw [← code.2.2.2]
  exact (vals.typed x mx code.2.1).2

/-- In particular, on the reals actually produced by SymbolChart the
same total projections return the original signed symbols at all rows. -/
theorem symbol_chart_projections {k X W C N O Z : V.obj}
    (sc : SymbolChart V k S z X J W C π Q B ρ N O Z d α β E H)
    (rd : PairReader V S π ρ Y G M) :
    ∃ dflt K F, V.mem dflt S ∧ ZeroCut V dflt ∧
      (∀ f, V.mem f K ↔ V.Map f S S) ∧ V.Map F V.omega K ∧
      ∀ n, V.mem n V.omega →
        Meas V.toSets S β S β (V.app F n) ∧
        SymbolValues V S β Q π ρ H Y M dflt n (V.app F n) ∧
        ∀ i, V.mem i X → V.app (V.app F n) (V.app Z i) = V.app (V.app N i) n := by
  obtain ⟨a,K,F,ma,za,hk,mF,rows⟩ := zero_symbol_projections sc.slots sc.sym.1 sc.chart rd
  refine ⟨a,K,F,ma,za,hk,mF,?_⟩
  intro n mn
  obtain ⟨meas,vals⟩ := rows n mn
  refine ⟨meas,vals,?_⟩
  intro i mi
  have read := chart_readback sc rd mi
  exact projection_on_code (G := G) (e := V.app C i) (E := E) (sc.reals.2 _ mi).1 vals
    ⟨⟨_,(sc.words.2 _ mi).1,(sc.encode _ mi).symm⟩,read⟩

end
end IU11122
