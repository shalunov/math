import IU11122SymbolBits

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable {N O Λ Δ Γ Ξ Φ Ψ Θ : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- The argument to the unchanged joint evaluator is formed from a
single checked real, its recovered digit graph and the array lookup
specified by its recovered symbols. Every valid lookup has the same
value. There is one generic throughout. -/
def RealReadout (X z J L W C N O Z τ : V.obj)
    (S' H' Y' F' M' Y reader bits : (𝓔).obj) :=
  ∀ i, V.mem i X →
    let w := (𝓔).app H' ((𝓔).app (ι Z) (ι i))
    let code := (𝓔).app F' w
    let rows := (𝓔).app M' w
    w = ι (V.app O i) ∧ (𝓔).mem w Y' ∧
    code = ι (V.app C i) ∧ rows = ι (V.app N i) ∧
    ∃ l r s d U Z₀,
      V.app W i = V.ordered (V.app C i) (V.ordered l r) ∧
      Serialized V k J L s d U Z₀ l r (V.app C i) ∧
      RowsAt 𝓔 (ι k) S' (ι z) (ι l) rows ∧
      (∃ D, SymbolBits 𝓔 (ι k) (ι z) (ι J) rows bits D ∧
        BitStream 𝓔 (ι k) (ι J) (ι l) bits D) ∧
      ∀ D, SymbolBits 𝓔 (ι k) (ι z) (ι J) rows bits D →
        (𝓔).mem ((𝓔).ordered code D) Y ∧
        (𝓔).app reader ((𝓔).ordered code D) = (𝓔).app (gen.name τ) (ι i)

theorem consume_real_code {S' α' β' E' H' Y' F' M' Y reader bits : (𝓔).obj}
    (gc : GroundCodes fair P p X τ Q q F M T J A L W B C π R₀)
    (sc : SymbolChart V k S z X J W C π K Λ ρ N O Z d α β E H)
    (ht : ∀ x, (𝓔).mem x S' ↔ SignedCut 𝓔 x) (ch : RealChart 𝓔 (ι d) S' α' β' E' H')
    (rd : PairReader 𝓔 S' (ι π) (ι ρ) Y' F' M')
    (jo : JointReadout fair P gen p X τ F M T J L W C Y reader bits) :
    RealReadout fair P gen X z J L W C N O Z τ S' H' Y' F' M' Y reader bits := by
  intro i mi
  obtain ⟨_,s,_,_,_,_,d₀,_,U,_,Z₀,l,r,_,ww,ser,_,_,D,_,bs,_,_,_,m,eq⟩ := jo i mi
  obtain ⟨ww',mw,ec,er⟩ := checked_readback P gen sc ht ch rd mi
  refine ⟨ww',mw,ec,er,l,r,s,d₀,U,Z₀,ww,ser,?_⟩
  rw [er,ec]
  have sz := checked_symbols P gen sc.sym ht
  have rows := checked_rows P gen sc.sym ht (sc.rows _ mi _ _ _ ww)
  have sb := (routed_bits sz rows).mpr bs
  refine ⟨rows,⟨D,sb,bs⟩,fun D' sb' => ?_⟩
  have sd := symbol_bits_unique (checked_slots P gen sc.slots).1 rows sb' sb
  rw [sd,← check_app P gen gc.2.2.1.2.2.1 mi]
  exact ⟨m,eq⟩

end
end IU11122
