import IU1635Iteration
import MixedSupportOrigin

/-! Exact restrictions of the actual §16.3.5 short-support order.
The prefix can be any lower set, including an unbounded union.
The complementary entries remain unchanged under every lift. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "P" => Prep θ ν
local notation "Atom" => ExactAtom V
variable {A B C : Set (Stage θ)}

theorem data_ext {x y : Data θ ν} (hg : x.graph = y.graph)
    (he : ∀ i a, (i,a) ∈ x.entries ↔ (i,a) ∈ y.entries) : x = y := by
  have hs : x.entries = y.entries := Set.ext fun z => he z.1 z.2
  cases x
  cases y
  congr

def keep (A : Set T) (d : Data θ ν) : Data θ ν :=
  ⟨d.graph,{z ∈ d.entries | z.1 ∈ A},(mk_le_mk_of_subset (sep_subset _ _)).trans_lt d.small⟩

theorem cut_keep (hA : IsLowerSet A) {i : T} (hi : i ∈ A) (d : Data θ ν) :
    cut i (keep A d) = cut i d := by
  refine data_ext rfl ?_
  intro j a
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hA h.2.le hi⟩,h.2⟩⟩

variable (g : Gates θ ν)

def read (hA : IsLowerSet A) (p : g.OrderAt B) : g.OrderAt A :=
  ⟨(p.val.1,keep A p.val.2),fun _ h => h.2,by
    intro i a ha
    have h := p.property.2 i a ha.1
    dsimp only
    rw [cut_keep hA ha.2]
    exact ⟨h.1,fun b hb => h.2 b hb.1⟩⟩

theorem read_mono (hA : IsLowerSet A) {p q : g.OrderAt B} (h : p ≤ q) :
    read g hA p ≤ read g hA q :=
  ⟨h.1,h.2.1,fun _ ha => ⟨h.2.2 ha.1,ha.2⟩⟩

theorem read_onto (hA : IsLowerSet A) (hab : A ⊆ B) :
    Function.Surjective (read g (B := B) hA) := by
  intro q
  let p : g.OrderAt B := ⟨q.val, fun z hz => hab (q.property.1 z hz), q.property.2⟩
  refine ⟨p,Subtype.ext (Prod.ext rfl (data_ext rfl ?_))⟩
  intro i a
  exact ⟨fun h => h.1,fun h => ⟨h,q.property.1 _ h⟩⟩

theorem cut_mono {d e : Data θ ν} (i : T) (h : d ≤ e) : cut i d ≤ cut i e :=
  ⟨h.1,fun _ hz => ⟨h.2 hz.1,hz.2⟩⟩

theorem lift_unchanged (hν : ν.IsRegular) (hA : IsLowerSet A) (hab : A ⊆ B)
    (p : g.OrderAt B) (q : g.OrderAt A) (hq : q ≤ read g hA p) :
    ∃ r ≤ p, read g hA r = q ∧ ∀ i ∉ A, ∀ a,
      (i,a) ∈ r.val.2.entries ↔ (i,a) ∈ p.val.2.entries := by
  let d : Data θ ν := ⟨q.val.2.graph,p.val.2.entries ∪ q.val.2.entries,
    (mk_union_le _ _).trans_lt (add_lt_of_lt hν.aleph0_le p.val.2.small q.val.2.small)⟩
  have hp : d ≤ p.val.2 := ⟨hq.2.1,subset_union_left⟩
  have hq' : d ≤ q.val.2 := ⟨le_rfl,subset_union_right⟩
  have early {i : T} {a : Atom} (hi : i ∈ A) (ha : (i,a) ∈ d.entries) :
      (i,a) ∈ q.val.2.entries := ha.elim (fun h => hq.2.2 ⟨h,hi⟩) id
  have late {i : T} {a : Atom} (hi : i ∉ A) (ha : (i,a) ∈ d.entries) :
      (i,a) ∈ p.val.2.entries := ha.elim id fun h => False.elim (hi (q.property.1 _ h))
  have legal : g.Legal q.val.1 d := by
    intro i a ha
    by_cases hi : i ∈ A
    · have h := q.property.2 i a (early hi ha)
      have le : (q.val.1,cut i d) ≤ (q.val.1,cut i q.val.2) := ⟨le_rfl,cut_mono i hq'⟩
      exact ⟨(g.one i a).lower le h.1,fun b hb => (g.two i a b).lower le (h.2 b (early hi hb))⟩
    · have h := p.property.2 i a (late hi ha)
      have le : (q.val.1,cut i d) ≤ (p.val.1,cut i p.val.2) := ⟨hq.1,cut_mono i hp⟩
      exact ⟨(g.one i a).lower le h.1,fun b hb => (g.two i a b).lower le (h.2 b (late hi hb))⟩
  let r : g.OrderAt B := ⟨(q.val.1,d),
    fun z hz => hz.elim (p.property.1 z) (fun h => hab (q.property.1 z h)),legal⟩
  refine ⟨r,⟨hq.1,hp⟩,Subtype.ext (Prod.ext rfl (data_ext rfl ?_)),?_⟩
  · intro i a
    exact ⟨fun h => early h.2 h.1,fun h => ⟨Or.inr h,q.property.1 _ h⟩⟩
  · intro i hi a
    exact ⟨late hi,Or.inl⟩

def projection (hν : ν.IsRegular) (g : Gates θ ν) (hA : IsLowerSet A) (hab : A ⊆ B) :
    Projection (g.OrderAt B) (g.OrderAt A) where
  read := read g hA
  mono := fun _ _ h => read_mono g hA h
  lift := fun p q h => by
    obtain ⟨r,hr,e,_⟩ := lift_unchanged g hν hA hab p q h
    exact ⟨r,hr,e⟩
  onto := read_onto g hA hab

theorem read_read (hA : IsLowerSet A) (hB : IsLowerSet B) (hab : A ⊆ B)
    (p : g.OrderAt C) :
    read g hA (read g hB p) = read g hA p := by
  apply Subtype.ext
  refine Prod.ext rfl (data_ext rfl ?_)
  intro i a
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hab h.2⟩,h.2⟩⟩

theorem projection_comp (hν : ν.IsRegular) (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hab : A ⊆ B) (hbc : B ⊆ C) :
    (projection hν g hB hbc).comp (projection hν g hA hab) =
      projection hν g hA (hab.trans hbc) := by
  have he : ∀ {X Y : Type u} [Preorder X] [Preorder Y] (p q : Projection X Y),
      p.read = q.read → p = q := by
    intro X Y _ _ p q
    cases p
    cases q
    exact fun h => by congr
  exact he _ _ (funext (read_read g hA hB hab))

def before (hν : ν.IsRegular) (g : Gates θ ν) (i : T) : Projection g.Full (g.Before i) :=
  projection hν g (isLowerSet_Iio i) (subset_univ _)

def between (hν : ν.IsRegular) (g : Gates θ ν) {i j : T} (h : i ≤ j) :
    Projection (g.Before j) (g.Before i) :=
  projection hν g (isLowerSet_Iio i) (Iio_subset_Iio h)

theorem before_comp (hν : ν.IsRegular) {i j : T} (h : i ≤ j) :
    (before hν g j).comp (between hν g h) = before hν g i :=
  projection_comp g hν _ _ _ _

theorem between_comp (hν : ν.IsRegular) {i j k : T} (h : i ≤ j) (h' : j ≤ k) :
    (between hν g h').comp (between hν g h) = between hν g (h.trans h') :=
  projection_comp g hν _ _ _ _

theorem before_name (hν : ν.IsRegular) {i j : T} (h : i ≤ j)
    (X : Name (PosetRO (g.Before i))) :
    (before hν g i).name X = (before hν g j).name ((between hν g h).name X) := by
  rw [← Projection.name_comp,before_comp]

theorem before_fixed (hν : ν.IsRegular) (i : T) (b : PosetRO g.Full) :
    (before hν g i).saturate b = b ↔ ∃ a, (before hν g i).pull a = b :=
  ((before hν g i).supported_iff_fixed b).symm.trans ((before hν g i).supported_iff_range b)

theorem fixed_mono (hν : ν.IsRegular) {i j : T} (h : i ≤ j) {b : PosetRO g.Full}
    (hb : (before hν g i).saturate b = b) : (before hν g j).saturate b = b := by
  obtain ⟨a,rfl⟩ := (before_fixed g hν i b).1 hb
  apply (before_fixed g hν j _).2
  exact ⟨(between hν g h).pull a,by rw [← Projection.pull_comp,before_comp]⟩

end MixedSupport.Gate
