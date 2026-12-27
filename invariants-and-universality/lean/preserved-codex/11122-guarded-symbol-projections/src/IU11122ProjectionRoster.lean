import IU11122SymbolOutput

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S Q J B π ρ α β δ d E H Y G M dflt K F : V.obj}
variable {x y z n q r t u v w f g a L U : V.obj}

/-- The bounded target for the second choice is the actual set of
maps S → S. The predicate reads the candidate graph at every input. -/
def ProjectionFormula (V : ZFCModel.{0}) (S Q π ρ H tag dflt n f : V.obj) :=
  ∀ x, V.mem x S → ∃ y, V.atPair f x y ∧ SymbolOutputRule V S Q π ρ H tag dflt n x y

theorem dProjectionFormula (V : ZFCModel.{0}) (S Q π ρ H tag dflt n f : Nat) :
    V.D (fun s => ProjectionFormula V (s S) (s Q) (s π) (s ρ) (s H)
      (s tag) (s dflt) (s n) (s f)) := by
  unfold ProjectionFormula
  apply D.every
  apply D.imp (D.atom V 0 (S+1))
  apply D.some
  exact (D.atPair V (f+2) 1 0).both (dSymbolOutputRule V
    (S+2) (Q+2) (π+2) (ρ+2) (H+2) (tag+2) (dflt+2) (n+2) 1 0)

/-- Simultaneous collection over the entire internal omega. The relation
contains graph witnesses and membership in the set of signed cuts.
Measurability of every selected function is derived after selection. -/
theorem projection_roster (sl : Slots V J Q B π ρ) (ch : RealChart V d S α β E H)
    (md : V.mem dflt S) :
    ∃ K F, (∀ f, V.mem f K ↔ V.Map f S S) ∧ V.Map F V.omega K ∧
      ∀ n, V.mem n V.omega → ∀ x, V.mem x S →
        SymbolOutputRule V S Q π ρ H V.one dflt n x (V.app (V.app F n) x) := by
  obtain ⟨K,hk⟩ := V.map_space S S
  obtain ⟨r,rel⟩ := V.relate V.omega K
    (push S (push Q (push π (push ρ (push H (push V.one (V.env dflt)))))))
    (fun s => ProjectionFormula V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (dProjectionFormula V 5 6 7 8 9 10 11 0 1)
  change V.Rel V.omega K r (ProjectionFormula V S Q π ρ H V.one dflt) at rel
  obtain ⟨F,mF,sel⟩ := select rel (by
    intro n mn
    obtain ⟨f,mf,rule⟩ := symbol_output_graph sl ch md mn
    exact ⟨_,(hk _).mpr mf,fun x mx => ⟨_,(mf.2 _ mx).2,rule _ mx⟩⟩)
  refine ⟨K,F,hk,mF,?_⟩
  intro n mn x mx
  have mf := (hk _).mp (mF.2 _ mn).1
  obtain ⟨y,xy,rule⟩ := sel n mn x mx
  rw [map_at mf xy]
  exact rule

/-- At a typed word the row is the actual signed value in M.
The default branch cannot be taken here. -/
theorem symbol_projection_readback (sl : Slots V J Q B π ρ)
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (ch : RealChart V d S α β E H)
    (rd : PairReader V S π ρ Y G M) (mn : V.mem n V.omega) (mx : V.mem x S)
    (rule : SymbolOutputRule V S Q π ρ H V.one dflt n x y)
    (typed : V.mem (V.app H x) Y) :
    GoodSymbol V Q π ρ H n x ∧ y = V.app (V.app M (V.app H x)) n := by
  obtain ⟨u,row,_⟩ := symbol_row_exists sl ch mn mx
  have eq := symbol_row_readback sl hs rd mn typed row
  have cut : SignedCut V u := by
    rw [eq]
    exact (hs _).mp ((rd.2.2.2 _ typed).2.1.2 _ mn).1
  exact ⟨⟨u,row,cut⟩,((symbol_output_value sl hs ch mn mx rule row).1 cut).trans eq⟩

end
end IU11122
