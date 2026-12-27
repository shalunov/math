import IU11122RealCoordinates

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

/-- Use any original ground family and any original named array and
joint reader. Only the signed chart and its two projections are new. -/
theorem read_same_chart {Y' b' S' c' reader bits : (𝓔).obj}
    (gc : GroundCodes fair P p X τ Q q F M T J A L W B C π R₀)
    (sc : SymbolChart V k S z X J W C π K Λ ρ N O Z d α β E H)
    (gp : p ∈ G) (nb : NamedBits fair P gen bits)
    (jr : JointReader 𝓔 (ι J) (ι L) Y' b' S' c' reader) :
    JointReadout fair P gen p X τ F M T J L W C Y' reader bits ∧
    ∃ α' β' E' H' U' F' M',
      RealDecoder 𝓔 S' (ι π) (ι ρ) (ι d) α' β' E' H' U' F' M' ∧
      RealReadout fair P gen X z J L W C N O Z τ S' H' U' F' M' Y' reader bits := by
  have jo := read_ground_codes fair P gen gc gp nb jr
  obtain ⟨α',β',E',H',ch⟩ := real_chart (carry_dyadic P gen sc.dy) jr.signed
  obtain ⟨U',F',M',de⟩ := real_decoder (checked_slots P gen sc.slots) jr.signed ch
  exact ⟨jo,α',β',E',H',U',F',M',de,consume_real_code fair P gen gc sc jr.signed ch de.pairs jo⟩

/-- The single map Z : X → S belongs to V before any generic is
chosen. Its old values recover the exact Baire code and original symbol
sequence for the very same serialized family. The named application is
pointwise for each generic containing the given positive condition. -/
theorem real_graph_reader (hp : Positive V.toSets b μ p) (tot : GraphBelow P p X τ)
    (hs : ∀ t, V.mem t S ↔ SignedCut V t) (mz : V.Map z k S) (iz : V.InjOn z k) :
    ∃ Q q F M T J A L W B C π R₀ K Λ ρ N O Z d α β E H Y D U,
      GroundCodes fair P p X τ Q q F M T J A L W B C π R₀ ∧
      SymbolChart V k S z X J W C π K Λ ρ N O Z d α β E H ∧
      RealDecoder V S π ρ d α β E H Y D U ∧
      V.Map Z X S ∧
      (∀ i, V.mem i X → CodeFor V E H Y D U (V.app C i) (V.app N i) (V.app Z i)) ∧
      ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G), p ∈ G →
        let V' := extension P g
        let chk := check P g
        Lexicon V' (chk J) (chk A) (chk L) ∧
        ∃ Y' b' S' c' reader bits α' β' E' H' U' F' M',
          NamedBits fair P g bits ∧ JointReader V' (chk J) (chk L) Y' b' S' c' reader ∧
          JointReadout fair P g p X τ F M T J L W C Y' reader bits ∧
          RealDecoder V' S' (chk π) (chk ρ) (chk d) α' β' E' H' U' F' M' ∧
          RealReadout fair P g X z J L W C N O Z τ S' H' U' F' M' Y' reader bits := by
  obtain ⟨Q,q,F,M,T,J,A,L,W,B,C,π,R₀,gc,_,all⟩ := joint_graph_reader fair P hp tot
  obtain ⟨K,Λ,ρ,N,O,Z,d,α,β,E,H,sc⟩ := collect_chart ⟨hs,mz,iz⟩ gc.2.1.1.1 gc.2.2.1 gc.2.2.2
  obtain ⟨Y,D,U,de⟩ := real_decoder sc.slots hs sc.chart
  refine ⟨Q,q,F,M,T,J,A,L,W,B,C,π,R₀,K,Λ,ρ,N,O,Z,d,α,β,E,H,Y,D,U,gc,sc,de,sc.reals,?_,?_⟩
  · intro i mi
    exact ⟨⟨_,(sc.words.2 _ mi).1,(sc.encode _ mi).symm⟩,chart_readback sc de.pairs mi⟩
  intro G g gp
  obtain ⟨lex,Y',b',S',c',reader,bits,nb,jr,jo⟩ := all g gp
  obtain ⟨α',β',E',H',ch⟩ := real_chart (carry_dyadic P g sc.dy) jr.signed
  obtain ⟨U',F',M',de'⟩ := real_decoder (checked_slots P g sc.slots) jr.signed ch
  exact ⟨lex,Y',b',S',c',reader,bits,α',β',E',H',U',F',M',nb,jr,jo,de',
    consume_real_code fair P g gc sc jr.signed ch de'.pairs jo⟩

end
end IU11122
