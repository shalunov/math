import IU11121Iterand
/-! Actual names for both first-stage carriers and order relations.
Only the scale clause needs an input scale. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 4000
open IU16410 IU16410.ZFCModel IU11121.InternalTree IU11121.Measured
namespace IU11121.Extension
variable {V : ZFCModel.{0}}

theorem edge_equiv (V : ZFCModel.{0}) (E x y : V.obj) :
    Forcing.HasEdge V.mem E x y ↔ V.atPair E x y := by
  have p (u a b : V.obj) (h : Forcing.IsPair V.mem u a b) : u = V.pair a b :=
    V.laws.ext _ _ fun w => (h w).trans (V.laws.pair_spec _ _ _).symm
  constructor
  · rintro ⟨z,a,b,e,h,k,l⟩
    rw [p z a b h,p a x x k,p b x y l] at e
    exact e
  · intro e
    exact ⟨V.ordered x y,V.singleton x,V.pair x y,e,V.laws.pair_spec _ _,
      V.laws.pair_spec _ _,V.laws.pair_spec _ _⟩

theorem empty_prefix (st : V.obj → Forcing.Stage V.toSets) (p : V.obj) :
    (trivialOrder V).valid p ↔ Forcing.Condition st V.empty p := by
  constructor
  · intro e
    change p = V.empty at e
    subst p
    have m : V.Map V.empty V.empty V.empty := ⟨fun t h => (V.laws.empty_spec t h).elim,
      fun t h => (V.laws.empty_spec t h).elim⟩
    exact ⟨⟨V.empty,V.empty,fun _ h => h,sub_bound (M := V) (fun t h =>
      (V.laws.empty_spec t h).elim),m⟩,fun i h => (V.laws.empty_spec i h).elim⟩
  · rintro ⟨⟨s,_,sub,_,m⟩,_⟩
    apply V.laws.ext
    intro t
    exact iff_of_false (fun h => by
      obtain ⟨i,hi,_⟩ := m.1 _ h
      exact V.laws.empty_spec _ (sub i hi)) (V.laws.empty_spec t)

theorem empty_extension (st : V.obj → Forcing.Stage V.toSets) (p q : V.obj)
    (hq : (trivialOrder V).valid q) :
    (trivialOrder V).below p q ↔ Forcing.Extension st V.empty p q := by
  change q = V.empty at hq
  subst q
  exact ⟨fun _ => ⟨fun _ ⟨_,h⟩ => (V.laws.empty_spec _ h).elim,
    fun i h => (V.laws.empty_spec i h).elim⟩,fun _ => trivial⟩

theorem stage_zero {G : Set V.obj} (g : Forcing.Generic (trivialOrder V) G)
    (d : Kind) (Φ N : (extension (trivialCode V) g).obj) :
    let W := extension (trivialCode V) g
    ∃ s : Forcing.Stage V.toSets, s.forcing = trivialOrder V ∧
      (∀ st : V.obj → Forcing.Stage V.toSets,
        (∀ p, s.forcing.valid p ↔ Forcing.Condition st V.empty p) ∧
        (∀ p q, s.forcing.valid p → s.forcing.valid q →
          (s.forcing.below p q ↔ Forcing.Extension st V.empty p q))) ∧
      (∀ a, g.mem a (g.name s.carrier) ↔ InternalTree.Condition W.toSets d Φ N a) ∧
      (∀ a b, Forcing.HasEdge g.mem (g.name s.relation) a b ↔
        Forcing.Refines (InternalTree.order W.toSets d Φ N) a b) ∧
      (Scale W.toSets Φ N → StageMeaning V.toSets s d) := by
  let W := extension (trivialCode V) g
  let P := InternalTree.order W.toSets d Φ N
  obtain ⟨C⟩ := tree_code (normalized (trivialCode V) g) d Φ N
  obtain ⟨u,hu⟩ := as_name g C.carrier
  obtain ⟨v,hv⟩ := as_name g C.edges
  have cm (a) : g.mem a (g.name u) ↔ P.valid a := by
    rw [hu]
    exact C.valid a
  have ce (a b) : Forcing.HasEdge g.mem (g.name v) a b ↔ Forcing.Refines P a b := by
    rw [hv]
    exact (edge_equiv W _ _ _).trans (C.edge _ _)
  let s : Forcing.Stage V.toSets := {
    forcing := trivialOrder V
    carrier := u
    relation := v
    reflexive := by
      intro U h
      obtain rfl := trivial_unique g h
      exact fun a m => (ce _ _).mpr (Forcing.self ((cm _).mp m))
    transitive := by
      intro U h
      obtain rfl := trivial_unique g h
      exact fun _ _ _ ab bc => (ce _ _).mpr (((ce _ _).mp ab).trans ((ce _ _).mp bc)) }
  refine ⟨s,rfl,fun st => ⟨empty_prefix (V := V) st,fun p q _ =>
    empty_extension (V := V) st p q⟩,cm,ce,?_⟩
  intro scale U h
  change Forcing.Generic (trivialOrder V) U at h
  obtain rfl := trivial_unique g h
  exact ⟨W,Equiv.refl g.Domain,Φ,N,fun _ _ => Iff.rfl,scale,cm,ce⟩

end IU11121.Extension
