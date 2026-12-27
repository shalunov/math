import IU11121Random
/-! A single function inside the very same extension, indexed by the
checked product of the ground ordinal and the ground natural numbers. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}

variable {k j x b ν p : V.obj} (fair : FairProduct V.toSets k j x b ν)
  (A : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
  (g : Generic (randomOrder V.laws fair.2.2.2.1) G)

def Select (M : Sets.{0}) (H X i v : M.obj) : Prop :=
  ∃ E, M.mem E H ∧ ∀ r, M.mem r E ↔ M.mem r X ∧ M.atPair r i v

theorem selected {i v : V.obj} (hi : V.mem i j) :
    Select (extension A g).toSets (filterObj A g) (check A g x) (check A g i) (check A g v) ↔
      ∃ E ∈ G, BitEvent V.toSets x i v E := by
  let c := check A g
  have read (r) (hr : V.mem r x) :
      (extension A g).atPair (c r) (c i) (c v) ↔ V.app r i = v := by
    have m := (fair.2.1 r).mp hr
    refine (old_edge A g r i v).trans ?_
    exact ⟨map_at m,fun h => h ▸ (m.2 _ hi).2⟩
  constructor
  · rintro ⟨u,hu,e⟩
    obtain ⟨E,hE,rfl⟩ := (filter_mem A g u).mp hu
    refine ⟨E,hE,fun r => ?_⟩
    refine (old_iff A g r E).symm.trans ((e (c r)).trans ?_)
    exact (and_congr_left' (old_iff A g r x)).trans (and_congr_right (read r))
  · rintro ⟨E,hE,e⟩
    refine ⟨c E,(in_filter A g E).mpr hE,?_⟩
    intro s
    constructor
    · intro hs
      obtain ⟨r,hr,rfl⟩ := (old_members A g _ _).mp hs
      obtain ⟨rx,rv⟩ := (e r).mp hr
      exact ⟨(old_iff A g _ _).mpr rx,(read _ rx).mpr rv⟩
    · rintro ⟨hx,h⟩
      obtain ⟨r,hr,rfl⟩ := (old_members A g _ _).mp hx
      exact (old_iff A g _ _).mpr ((e r).mpr ⟨hr,(read _ hr).mp h⟩)

theorem internal_array :
    let B := extension A g
    let c := check A g
    ∃ F, B.Map F (c j) B.two ∧
      (∀ i v, V.mem i j → V.mem v V.two →
        (B.app F (c i) = c v ↔ ∃ E ∈ G, BitEvent V.toSets x i v E)) ∧
      ∀ u a e, FiniteSubset V.toSets u j → V.Map a u V.two →
        Cylinder V.toSets x u a e → e ∈ G → ∀ i, V.mem i u → B.app F (c i) = c (V.app a i) := by
  let B := extension A g
  let c := check A g
  have two : c V.two = B.two := by
    change check A g (V.succ (V.succ V.empty)) = (target A g).succ ((target A g).succ (check A g V.empty))
    rw [old_succ,old_succ]
  obtain ⟨bits,spec,read⟩ := array V.laws fair g
  have eq (i) (hi : V.mem i j) (y) (hy : V.mem y V.two) :
      (∃ E ∈ G, BitEvent V.toSets x i y E) ↔ bits i hi = y := by
    constructor
    · rintro ⟨E,hE,e⟩
      obtain ⟨f,app⟩ := singleton_map V.laws i hy
      have ct : Cylinder V.toSets x (V.singleton i) (V.singleton (V.ordered i y)) E := by
        intro r
        apply (e r).trans
        apply and_congr_right
        intro _
        exact ⟨fun er j' hj => by rw [(Forcing.singleton_iff V.laws _ _).mp hj,er,app],
          fun h => (h i ((Forcing.singleton_iff V.laws _ _).mpr rfl)).trans app⟩
      exact (read _ _ _ (finite_singleton V.laws hi) f ct hE i hi
        ((Forcing.singleton_iff V.laws _ _).mpr rfl)).trans app
    · intro h
      exact h ▸ (spec i hi).2
  obtain ⟨F,hF⟩ := B.relate (c j) (c V.two) (push (filterObj A g) (B.env (c x)))
    (fun s => Select B.toSets (s 2) (s 3) (s 0) (s 1)) (by
      change B.D (fun s => Select B.toSets (s 5) (s 6) (s 0) (s 1))
      unfold Select
      int16410)
  obtain ⟨m,val⟩ := hF.map (by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := (old_members A g j t).mp ht
    refine ⟨c (bits i hi),(old_iff A g _ _).mpr (spec i hi).1,
      (selected fair A g hi).mpr (spec i hi).2,?_⟩
    intro z hz hit
    obtain ⟨v,hv,rfl⟩ := (old_members A g V.two z).mp hz
    exact congrArg c ((eq i hi v hv).mp ((selected fair A g hi).mp hit)).symm)
  have app (i) (hi : V.mem i j) : B.app F (c i) = c (bits i hi) := by
    obtain ⟨v,hv,e⟩ := (old_members A g V.two _).mp (m.2 (c i) ((old_iff A g _ _).mpr hi)).1
    have sel : Select B.toSets (filterObj A g) (c x) (c i) (B.app F (c i)) :=
      val (c i) ((old_iff A g _ _).mpr hi)
    change c v = B.app F (c i) at e
    rw [← e] at sel
    exact e.symm.trans (congrArg c ((eq i hi v hv).mp ((selected fair A g hi).mp sel)).symm)
  refine ⟨F,two ▸ m,?_,?_⟩
  · intro i v hi hv
    change B.app F (c i) = c v ↔ _
    rw [app _ hi,eq _ hi _ hv]
    exact ⟨fun e => check_injective A g e,congrArg c⟩
  · intro u a e hu ha he h i hi
    exact (app i (hu.1 i hi)).trans (congrArg c (read u a e hu ha he h i (hu.1 i hi) hi))

end IU11121.Extension
