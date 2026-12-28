import ArityAll1636

/-! Internal inverse-image operator and images of internal countable
families. Every graph constructed here belongs to the quotient. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

def Pull {U : Ultra A} (G X B T : Obj U) :=
  Cut X T fun x => ∃ y ∈ B, Edge G x y

theorem SectionName.pull {G X B T : ∀ V : Ultra A, Obj V} (g : SectionName G)
    (x : SectionName X) (b : SectionName B) (t : SectionName T) :
    Local (fun V => Pull (G V) (X V) (B V) (T V)) := by
  unfold Pull
  open SectionName in
    exact x.cutting t (P := fun V a => ∃ y ∈ B V, Edge (G V) a y) (fun a =>
      Local.ex fun y => ((raw y).belongs b).and (g.edge (raw a) (raw y)))

theorem pull_exists (G X B : Obj U) : ∃ T, Pull G X B T := by
  obtain ⟨g,rfl⟩ := onto U G
  obtain ⟨x,rfl⟩ := onto U X
  obtain ⟨b,rfl⟩ := onto U B
  obtain ⟨T,h⟩ := Local.cut (S := fun V a => ∃ y ∈ obj V b, Edge (obj V g) a y)
    (fun a => Local.ex fun y => ((SectionName.raw y).belongs (.raw b)).and
      ((SectionName.raw g).edge (.raw a) (.raw y))) x
  exact ⟨obj U T,h U⟩

theorem pull_graph (G X Y : Obj U) : ∃ H, Arr H (power Y) (power X) ∧
    ∀ B T, Edge H B T → Pull G X B T := by
  obtain ⟨g,rfl⟩ := onto U G
  obtain ⟨x,rfl⟩ := onto U X
  obtain ⟨y,rfl⟩ := onto U Y
  let S (V : Ultra A) (z : Obj V) := ∃ B T, z = opair B T ∧ Pull (obj V g) (obj V x) B T
  have l (z : Name A) : Local (fun V => S V (obj V z)) := by
    unfold S
    open SectionName in
      exact Local.ex fun b => Local.ex fun t => ((raw z).equal ((raw b).ordered (raw t))).and
        ((raw g).pull (raw x) (raw b) (raw t))
  obtain ⟨D,hD⟩ := ((SectionName.raw y).subsets.cart (SectionName.raw x).subsets)
  dsimp only at hD
  obtain ⟨H,hH⟩ := Local.cut (S := S) l D
  have he (B T : Obj U) : Edge (obj U H) B T ↔
      (B ∈ power (obj U y) ∧ T ∈ power (obj U x)) ∧ Pull (obj U g) (obj U x) B T := by
    rw [Edge,hH,← hD,pair_iff]
    refine and_congr_right fun _ => ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
    rintro ⟨b,t,e,h⟩
    obtain ⟨rfl,rfl⟩ := (opair_eq U).mp e
    exact h
  refine ⟨obj U H,⟨fun z hz => ?_,?_⟩,fun _ _ h => ((he ..).mp h).2⟩
  · rw [hD];exact ((hH U z).mp hz).1
  intro B hb
  obtain ⟨T,ht⟩ := pull_exists (obj U g) (obj U x) B
  have sub := (mem_power U _ T).mpr (show Sub T (obj U x) from fun a ha => ((ht a).mp ha).1)
  refine ⟨T,⟨sub,(he ..).mpr ⟨⟨hb,sub⟩,ht⟩⟩,fun t h => ext U fun z => ?_⟩
  exact (((he ..).mp h.2).2 z).trans (ht z).symm

theorem Listed.image {F X Y D : Obj U} (l : Listed D) (s : Sub D X) (f : Arr F X Y) :
    ∃ C, Listed C ∧ ∀ y, y ∈ C ↔ ∃ x ∈ D, Edge F x y := by
  obtain ⟨g,rfl⟩ := onto U F
  obtain ⟨d,rfl⟩ := onto U D
  obtain ⟨y,rfl⟩ := onto U Y
  obtain ⟨c,hc⟩ := Local.cut (S := fun V z => ∃ x ∈ obj V d, Edge (obj V g) x z)
    (fun z => Local.ex fun x => ((SectionName.raw x).belongs (.raw d)).and
      ((SectionName.raw g).edge (.raw x) (.raw z))) y
  have e (a) : a ∈ obj U c ↔ ∃ x ∈ obj U d, Edge (obj U g) x a :=
    (hc U a).trans ⟨And.right,fun h => ⟨(f.bounds h.choose_spec.2).2,h⟩⟩
  refine ⟨_,?_,e⟩
  obtain ⟨p,hp,sp⟩ := l
  have px : Arr p (omega U) X := by
    constructor
    · intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := (prod_iff U ..).mp (hp.1 _ hz)
      exact (pair_iff U ..).mpr ⟨ha,s b hb⟩
    · intro a ha
      obtain ⟨b,hb,eb⟩ := hp.value ha
      exact ⟨b,⟨s b hb,eb⟩,fun _ h => hp.unique h.2 eb⟩
  obtain ⟨H,hH,k⟩ := compose U px f
  have pairs (a) (ha : a ∈ omega U) : ∃ z ∈ obj U c, Edge H a z := by
    obtain ⟨b,hb,eb⟩ := hp.value ha
    obtain ⟨z,_,ez⟩ := f.value (s b hb)
    exact ⟨z,(e _).mpr ⟨_,hb,ez⟩,k _ _ _ eb ez⟩
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨a,ha,b,_,rfl⟩ := (prod_iff U ..).mp (hH.1 _ hz)
    obtain ⟨w,hw,ew⟩ := pairs a ha
    rw [hH.unique (y := b) hz ew]
    exact (pair_iff U ..).mpr ⟨ha,hw⟩
  · intro a ha
    obtain ⟨w,hw,ew⟩ := pairs a ha
    exact ⟨w,⟨hw,ew⟩,fun _ h => hH.unique h.2 ew⟩
  · intro z hz
    obtain ⟨b,hb,eb⟩ := (e z).mp hz
    obtain ⟨a,ha,ea⟩ := sp b hb
    exact ⟨a,ha,k _ _ _ ea eb⟩
end IU.Model1636.Extension
