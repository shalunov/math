import MixedSupportGateReady

/-! The actual source pair is decided in its proper prefix. The guest
on larger orders is exactly the pull of that same prefix name. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "P" => Prep θ ν
local notation "Atom" => ExactAtom V
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem targets_dense (hν : ν.IsRegular) {A : Set T} (p : g.OrderAt A) :
    ∃ q ≤ p, q.val.1 = p.val.1 ∧ q.val.2.entries = p.val.2.entries ∧
      ∀ a ∈ q.val.2.entries, a.2.targetVertex ∈ q.val.2.graph.vertices := by
  let S := (fun a : T × Atom => a.2.targetVertex) '' p.val.2.entries
  have hs : #S < ν := mk_image_le.trans_lt p.val.2.small
  let d : Data θ ν := {p.val.2 with graph := firstGraphEnsureVertices hν S hs p.val.2.graph}
  have le : d ≤ p.val.2 := ⟨firstGraphEnsureVertices_le hν S hs _,Subset.rfl⟩
  have ok : g.Legal p.val.1 d := by
    intro t a ha
    have h := p.property.2 t a ha
    have e : (p.val.1,cut t d) ≤ (p.val.1,cut t p.val.2) := ⟨le_rfl,cut_mono t le⟩
    exact ⟨(g.one t a).lower e h.1,fun b hb => (g.two t a b).lower e (h.2 b hb)⟩
  exact ⟨⟨(p.val.1,d),p.property.1,ok⟩,⟨le_rfl,le⟩,rfl,rfl,fun _ h => Or.inr ⟨_,h,rfl⟩⟩

theorem signed_prefix (F : Realization g) {A : Set T} (q : g.OrderAt A)
    (targets : ∀ a ∈ q.val.2.entries, a.2.targetVertex ∈ q.val.2.graph.vertices)
    {i : T} {x y z w : V} (hx : (i,.image x z) ∈ q.val.2.entries)
    (hy : (i,.image y w) ∈ q.val.2.entries) :
    let r := read g (isLowerSet_Iio i) q
    (q.val.2.graph.edge z w → condition r ≤ F.bit i x y) ∧
      (¬q.val.2.graph.edge z w → condition r ≤ (F.bit i x y)ᶜ) := by
  let r := read g (isLowerSet_Iio i) q
  let f := g.head (Iio i)
  have he := ((stageTwoTest_maps f (F.guest i) r x y z w).1
    ((atStage (F.tests i) q).together _ hx _ hy)).2
  constructor
  · intro h
    rw [inf_eq_left.2 (f.edge_pos r h)] at he
    exact he.ge.trans inf_le_right
  · intro h
    have ne : condition r ≤ (f.edge z w)ᶜ := f.edge_neg r (targets _ hx) (targets _ hy) h
    refine le_compl_iff_disjoint_right.2 (disjoint_iff_inf_le.2 ?_)
    exact he.le.trans ((inf_le_inf ne le_rfl).trans (disjoint_iff_inf_le.1 disjoint_compl_left))

theorem source_fixed (hν : ν.IsRegular) (F : Realization g) (i : T) (x y : V) :
    let π := before hν g i
    let b := checkedGraphRead (succ ν).ord (succ ν).ord (π.name (F.guest i)) x y
    π.saturate b = b ∧ π.project b = F.bit i x y ∧
      ∀ j (h : i ≤ j), (before hν g j).saturate b = b ∧
        π.name (F.guest i) = (before hν g j).name ((between hν g h).name (F.guest i)) := by
  dsimp only [checkedGraphRead]
  rw [Projection.name_edge]
  have eq := ((before hν g i).supported_iff_fixed _).1
    ((before hν g i).supported_pull (F.bit i x y))
  exact ⟨eq,Projection.project_pull _ _,fun j h => ⟨fixed_mono g hν h eq,before_name g hν h _⟩⟩

end MixedSupport.Gate
