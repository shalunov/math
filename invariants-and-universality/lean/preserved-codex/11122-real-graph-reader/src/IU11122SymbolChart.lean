import IU11122SymbolRoster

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

/-- The maps N, O and Z are respectively the actual signed roster,
the tagged subset of omega and its single signed real. -/
structure SymbolChart (V : ZFCModel.{0}) (k S z X J W C π Q B ρ N O Z d α β E H : V.obj) : Prop where
  sym : Symbols V k S z
  slots : Slots V J Q B π ρ
  dy : Dyadic V d
  chart : RealChart V d S α β E H
  family : ∃ Y, V.Map N X Y
  rows : ∀ i, V.mem i X → ∀ a l r, V.app W i = V.ordered a (V.ordered l r) →
      RowsAt V k S z l (V.app N i)
  words : V.Map O X (V.power V.omega)
  data : ∀ i, V.mem i X → ChartInput V S π ρ (V.app O i) (V.app C i) (V.app N i)
  reals : V.Map Z X S
  encode : ∀ i, V.mem i X → V.app Z i = V.app E (V.app O i)

theorem collect_chart (sz : Symbols V k S z) (jp : V.Product V.omega V.omega J)
    (cm : CodeMap V k X J L T W B C) (rg : RealGraphs V X C J π R₀) :
    ∃ Q K ρ N O Z d α β E H, SymbolChart V k S z X J W C π Q K ρ N O Z d α β E H := by
  obtain ⟨d,dy⟩ := make_dyadic V
  obtain ⟨α,β,E,H,ch⟩ := real_chart dy sz.1
  obtain ⟨Q,K,ρ,sl⟩ := make_slots jp rg
  obtain ⟨Y,N,mn,hy,rows⟩ := collect_symbols cm sz
  obtain ⟨O,mo,pa⟩ := collect_pair sl rg mn
  obtain ⟨Z,mz,enc⟩ := compose_internal mo ch.1.1
  exact ⟨Q,K,ρ,N,O,Z,d,α,β,E,H,sz,sl,dy,ch,⟨_,mn⟩,rows,mo,fun i mi =>
    ⟨(cm.2.1 _).mp (cm.2.2.1.2 _ mi).1,(hy _).mp (mn.2 _ mi).1,pa _ mi⟩,mz,enc⟩

theorem chart_readback (sc : SymbolChart V k S z X J W C π Q K ρ N O Z d α β E H)
    (rd : PairReader V S π ρ Y F M) (mi : V.mem i X) :
    let w := V.app H (V.app Z i)
    V.mem w Y ∧ V.app F w = V.app C i ∧ V.app M w = V.app N i := by
  dsimp only
  rw [sc.encode _ mi,sc.chart.2.1.2.1 _ ((V.laws.power_spec _ _).mp (sc.words.2 _ mi).1)]
  exact pair_recover sc.slots sc.sym.1 rd (sc.data _ mi)

theorem chart_tests (sc : SymbolChart V k S z X J W C π Q K ρ N O Z d α β E H)
    (sig : Sigma V.toSets X b) :
    Meas V.toSets X b S β Z ↔ CoordinateTests V X b (V.app C) (V.app N) :=
  signed_pair_meas_iff sc.slots sig sc.chart sc.words sc.data sc.reals sc.encode

end
end IU11122
