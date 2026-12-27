import IU11122JointInputBorel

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

theorem rays_unique (rb : Rays V S b) (rc : Rays V S c) : b = c :=
  V.laws.ext _ _ fun i => ⟨rb.2.2 _ rc.1 rc.2.1 i,rc.2.2 _ rb.1 rb.2.1 i⟩

/-- Feed a total chart and a total measurable lookup to the original
joint reader. The last field exposes the actual stream at typed words. -/
structure ChartFeed (V : ZFCModel.{0}) (S β J Y H F M T reader g : V.obj) : Prop where
  measurable : Meas V.toSets S β S β g
  atWord : ∀ y, V.mem y S → V.mem (V.app H y) Y →
    ∃ D, V.Map D J V.two ∧
      (∀ n m, V.mem n V.omega → V.mem m V.omega →
        (V.app D (V.ordered n m) = V.one ↔ V.mem m (V.app T (V.app (V.app M (V.app H y)) n)))) ∧
      V.app g y = V.app reader (V.ordered (V.app F (V.app H y)) D)

theorem chart_feed (sl : Slots V J Q B π ρ) (dec : RealDecoder V S π ρ d α β E H Y F M)
    (jr : JointReader V J L X b S c e) (rt : Rays V (V.power V.omega) γ)
    (mt : Meas V.toSets S β (V.power V.omega) γ T) :
    ∃ g, ChartFeed V S β J Y H F M T e g := by
  have rb := dec.chart.2.2.2.1
  obtain rfl := rays_unique rb jr.rays
  obtain ⟨K,C,bc⟩ := total_baire_codes sl dec.chart dec.pairs
  obtain ⟨_,A,P,_,_,_,mp,pro⟩ := zero_symbol_projections sl jr.signed dec.chart dec.pairs
  obtain ⟨W,D,pw⟩ := projected_words sl.1 rb mp (fun n mn => (pro n mn).1) rt mt
  obtain ⟨f,mf,pair⟩ := joint_input_graph rb.1 sl.1 bc pw jr.source
  obtain ⟨g,mg,out⟩ := chain_meas mf jr.measurable
  refine ⟨g,mg,?_⟩
  intro y my typed
  refine ⟨_,pw.map y my,?_,?_⟩
  · intro n m mn mm
    rw [pw.read y my n m mn mm,((pro _ mn).2.typed y my typed).2]
  rw [out y my,pair y my,bc.typed y my typed]

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

variable {N O Λ C₀ E₀ : V.obj}

/-- On each retained input, recover the original coordinate at the
same position. The empty-index branch has no coordinate application. -/
theorem retained_stream {S' β' γ' array out stream : (𝓔).obj}
    (sym : Symbols V k S z) (hs : ∀ t, (𝓔).mem t S' ↔ SignedCut 𝓔 t) (jp : V.Product V.omega V.omega J)
    (rows : RetainedRosters V k S z W C N E₀ I C₀ h U D)
    (lookup : NamedSymbolStrings fair P gen z I C₀ h S' β' γ' array out)
    (ma : V.mem a E₀) (map : (𝓔).Map stream (ι J) (𝓔).two)
    (read : ∀ n m, (𝓔).mem n (𝓔).omega → (𝓔).mem m (𝓔).omega →
      ((𝓔).app stream ((𝓔).ordered n m) = (𝓔).one ↔
        (𝓔).mem m ((𝓔).app out ((𝓔).app (ι (V.app N a)) n)))) :
    BitStream 𝓔 (ι k) (ι J) (ι (V.app D a)) array stream := by
  have jp' := check_product P gen jp
  have rr := (rows.stored a ma).2.1
  refine ⟨map,?_,?_⟩
  · intro emp i mi
    have ke : k = V.empty := check_injective P gen emp
    have ce := (rows.dummy ke).2.1
    obtain ⟨n,m,mn,mm,rfl⟩ := (jp' _).mp mi
    obtain ⟨v,mv,rfl⟩ := (old_members P gen V.omega n).mp mn
    have eq := read _ _ mn mm
    rw [check_app P gen rr.1 mv,lookup.empty ce _ ((hs _).mpr (signedCut_check P gen ((sym.1 _).mp (rr.1.2 _ mv).1)))] at eq
    exact ((two_iff (𝓔).laws _).mp (map.2 _ mi).1).resolve_right
      (fun yes => (𝓔).laws.empty_spec _ (eq.mp yes))
  intro n m i mn mm ni
  have ne : k ≠ V.empty := by
    intro ke
    rw [(rows.dummy ke).2.2 a ma |>.1] at ni
    exact old_empty P gen _ ni
  obtain ⟨v,mv,rfl⟩ := (old_members P gen V.omega n).mp mn
  obtain ⟨ml,active⟩ := rows.active ne a ma
  obtain ⟨mi,_,label,_⟩ := active _ mv
  have ie := (map_at (check_map P gen ml) ni).symm.trans (check_app P gen ml mv)
  subst i
  obtain ⟨_,mem,back,hit⟩ := lookup.old _ mi
  have eq := read _ _ mn mm
  rw [check_app P gen rr.1 mv,label,hit,and_iff_right mm] at eq
  have valid := (lookup.lookup.address _ mem _ mm).2.2
  rw [back] at valid
  exact two_value_ext (map.2 _ ((jp' _).mpr ⟨_,_,mn,mm,rfl⟩)).1 valid eq

end
end IU11122
