import IU11122GroupNames

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

open IU16410.CohenRealization.BinaryNames (childBound)

/-- Candidate signed rational r, checked index i, function τ.
Bind the value z and test the actual graph edge (i,z) and r ∈ z. -/
def valueFormula : Formula :=
  Syntax.ex (Syntax.both (Syntax.entry 3 2 0) (.mem 1 0))

theorem value_holds (V : ZFCModel.{0}) (env : Nat → V.obj) (r : V.obj) :
    valueFormula.holds V.mem (push r env) ↔
      ∃ z, V.atPair (env 1) (env 0) z ∧ V.mem r z := by
  unfold valueFormula
  rw [Syntax.holds_ex V.toSets]
  apply exists_congr
  intro z
  rw [Syntax.holds_both V.toSets,Syntax.holds_entry V.toSets _ V.laws]
  rfl

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

def GraphBelow (p X τ : V.obj) :=
  ∀ {G : Set V.obj} (g : Generic R G), p ∈ G →
    ∃ S, (extension P g).Map (g.name τ) (check P g X) S ∧
      ∀ z, (extension P g).mem z S ↔ SignedCut (extension P g) z

theorem check_labels (X : V.obj) :
    ∃ Y f, V.Map f X Y ∧ ∀ i, V.mem i X → Checked V P.carrier i (V.app f i) := by
  let rule : GroundRelation V := fun e i y => Checked V (e 0) i y
  have defR : InternallyCodedRelation V rule := fun idx i j => dChecked V (idx 0) i j
  exact collect_graph defR (V.env P.carrier) (fun z _ => labels_total V P.carrier z)

theorem signed_old {u : (𝓔).obj} (hu : SignedQ 𝓔 u) :
    ∃ s, SignedQ V s ∧ ι s = u := by
  obtain ⟨_,rise⟩ := hu.rise
  obtain ⟨s,_,h,e,_⟩ := rise_from_ground P gen rise
  exact ⟨s,h.valid.1,e⟩

theorem entry_value (tot : GraphBelow P p X τ) (gp : p ∈ G)
    (hi : V.mem i X) (checki : Checked V P.carrier i u)
    (sq : ∀ r, V.mem r Q ↔ SignedQ V r) (checkQ : Checked V P.carrier Q a)
    (code : FixedSub R a σ valueFormula (push u (V.env τ))) :
    gen.name σ = (𝓔).app (gen.name τ) (ι i) ∧ SignedCut 𝓔 (gen.name σ) := by
  obtain ⟨S,m,hs⟩ := tot gen gp
  have ix : (𝓔).mem (ι i) (ι X) := (old_iff P gen _ _).mpr hi
  have valid := (hs _).mp (m.2 _ ix).1
  suffices e : gen.name σ = (𝓔).app (gen.name τ) (ι i) from ⟨e,e.symm ▸ valid⟩
  apply (𝓔).laws.ext
  intro z
  apply (fixed_sub_value gen code z).trans
  have h := value_holds 𝓔 (gen.name ∘ push u (V.env τ)) z
  change _ ↔ ∃ w, (𝓔).atPair (gen.name τ) (gen.name u) w ∧ (𝓔).mem z w at h
  apply (and_congr Iff.rfl h).trans
  rw [← check_eq P gen checkQ,← check_eq P gen checki]
  constructor
  · rintro ⟨_,w,hw,mz⟩
    exact (map_at m hw).symm ▸ mz
  intro mz
  obtain ⟨s,sg,e⟩ := signed_old P gen (valid.2.2.1 z mz).1
  exact ⟨(old_members P gen _ _).mpr ⟨s,(sq _).mpr sg,e⟩,_,(m.2 _ ix).2,mz⟩

def ValueFamily (p X τ f : V.obj) :=
  ∀ i, V.mem i X → ∀ {G : Set V.obj} (g : Generic R G), p ∈ G →
    g.name (V.app f i) = (extension P g).app (g.name τ) (check P g i) ∧
    SignedCut (extension P g) (g.name (V.app f i))

theorem value_names (tot : GraphBelow P p X τ) :
    ∃ Y f, V.Map f X Y ∧ ValueFamily P p X τ f := by
  obtain ⟨Q,hQ⟩ := signed_pool V
  obtain ⟨a,ha⟩ := labels_total V P.carrier Q
  obtain ⟨T,hT⟩ := V.cartesian (childBound V a) P.carrier
  obtain ⟨_,f,mf,hf⟩ := check_labels P X
  obtain ⟨g,mg,hg⟩ := name_map P mf valueFormula a τ T hT
  exact ⟨_,g,mg,fun i hi _ gen gp => entry_value P gen tot gp hi (hf _ hi) hQ ha (hg _ hi)⟩

end
end IU11122
