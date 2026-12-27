import IU11122ChartFeed

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

variable {N O Λ C₀ E₀ : V.obj}

/-- At checked real codes the Borel feed is evaluated by the actual
reader at its checked digit graph and its original named bits. -/
theorem named_feed_at {S' β' γ' array out f' H' Y' F' M' Y₀ reader : (𝓔).obj}
    (sc : SymbolChart V k S z X J W C π K Λ ρ N O Z d α β E H)
    (hs : ∀ t, (𝓔).mem t S' ↔ SignedCut 𝓔 t)
    (rows : RetainedRosters V k S z W C N E₀ I C₀ h U D)
    (lookup : NamedSymbolStrings fair P gen z I C₀ h S' β' γ' array out)
    (feed : ChartFeed 𝓔 S' β' (ι J) Y' H' F' M' out reader f')
    (rr : RealReadout fair P gen X z J L W C N O Z τ S' H' Y' F' M' Y₀ reader array)
    (ma : V.mem a E₀) (mx : V.mem a X) :
    (𝓔).app f' (ι (V.app Z a)) = (𝓔).app (gen.name τ) (ι a) := by
  have r := rr a mx
  dsimp only at r
  rw [check_app P gen sc.reals mx] at r
  obtain ⟨_,typed,_,er,l,r,_,_,_,_,ww,_,rh,_,reads⟩ := r
  have my := (hs _).mpr (signedCut_check P gen ((sc.sym.1 _).mp (sc.reals.2 _ mx).1))
  obtain ⟨stream,map,read,val⟩ := feed.atWord _ my typed
  rw [er] at read
  have bs := retained_stream fair P gen sc.sym hs sc.slots.1 rows lookup ma map read
  rw [(rows.stored _ ma).2.2 _ _ _ ww] at bs
  have correct := (routed_bits (checked_symbols P gen sc.sym hs) rh).mpr bs
  exact val.trans (reads _ correct).2

theorem named_borel_feed {S' β' α' array H' Y' F' M' E' Y₀ b' c' reader : (𝓔).obj}
    (sc : SymbolChart V k S z X J W C π K Λ ρ N O Z d α β E H)
    (res : IndexRestriction V k z Q I C₀ f h)
    (rows : RetainedRosters V k S z W C N E₀ I C₀ h U D) (sub : V.sub E₀ X)
    (nb : NamedBits fair P gen array)
    (jr : JointReader 𝓔 (ι J) (ι L) Y₀ b' S' c' reader)
    (dec : RealDecoder 𝓔 S' (ι π) (ι ρ) (ι d) α' β' E' H' Y' F' M')
    (rr : RealReadout fair P gen X z J L W C N O Z τ S' H' Y' F' M' Y₀ reader array) :
    ∃ g', Meas (𝓔).toSets S' β' S' β' g' ∧
      ∀ a, V.mem a E₀ → (𝓔).app g' (ι (V.app Z a)) = (𝓔).app (gen.name τ) (ι a) := by
  obtain ⟨γ',out,lookup,_,_⟩ :=
    retained_position_lookup fair P gen sc.sym res rows nb jr.signed dec.chart.2.2.2.1
  obtain ⟨g',feed⟩ := chart_feed (checked_slots P gen sc.slots) dec jr lookup.target lookup.lookup.measurable
  exact ⟨g',feed.measurable,fun a ma =>
    named_feed_at fair P gen sc jr.signed rows lookup feed rr ma (sub a ma)⟩

end
end IU11122
