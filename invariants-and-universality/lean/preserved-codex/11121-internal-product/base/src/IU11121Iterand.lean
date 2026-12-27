import IU11121TreeCode
/-! Construct the two actual set orders. The carrier and every edge
live in the model where the local forcing is used. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 4000
open IU16410 IU16410.ZFCModel IU11121.InternalTree IU11121.Measured
namespace IU11121.Extension
variable {V : ZFCModel.{0}}

open IU16410.CohenRealization
theorem tree_code (std : StandardApp V) (d : Kind) (Φ N : V.obj) :
    Nonempty (Presentation (V := V) (InternalTree.order V.toSets d Φ N)) := by
  obtain ⟨H,t,h⟩ := ground_transitive_cover V (V.pair V.omega N)
  have ho := t _ h _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have hn := t _ h _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨C,cut⟩ := V.cut (tower V H 13) (push Φ (V.env N)) _ (codeCondition std d 1 2 0)
  have member (p) : V.mem p C ↔ InternalTree.Condition V.toSets d Φ N p :=
    (cut p).trans ⟨And.right,fun hp => ⟨condition_bound (V := V) std d t ho hn hp,hp⟩⟩
  obtain ⟨E,e⟩ := V.relate C C (V.env V.empty)
    (fun s => InternalTree.Refines V.toSets (s 0) (s 1)) (codeRefines std 0 1)
  refine ⟨C,E,member,?_⟩
  intro p q
  constructor
  · intro pq
    obtain ⟨a,b,ha,hb,w⟩ := e.1 _ pq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
    exact ⟨(member _).mp ha,(member _).mp hb,(e.2 p q ha hb).mp pq⟩
  · rintro ⟨hp,hq,pq⟩
    exact (e.2 _ _ ((member p).mpr hp) ((member q).mpr hq)).mpr pq

def trivialOrder (V : ZFCModel.{0}) : Forcing.Order V.toSets :=
  ⟨fun p => p = V.empty,fun _ _ => True,fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩

def trivialCode (V : ZFCModel.{0}) : Presentation (V := V) (trivialOrder V) where
  carrier := V.singleton V.empty
  edges := V.singleton (V.ordered V.empty V.empty)
  valid := Forcing.singleton_iff V.laws V.empty
  edge := by
    intro p q
    refine (Forcing.singleton_iff V.laws _ _).trans ⟨fun e => ?_,?_⟩
    · obtain ⟨u,v⟩ := ordered_inj (M := V) e
      exact ⟨u,v,trivial⟩
    · rintro ⟨hp,hq,_⟩
      exact congrArg₂ V.ordered hp hq

theorem trivial_unique {G U : Set V.obj} (g : Forcing.Generic (trivialOrder V) G)
    (h : Forcing.Generic (trivialOrder V) U) : G = U := by
  have sub {A B : Set V.obj} (s : Forcing.Generic (trivialOrder V) A)
      (t : Forcing.Generic (trivialOrder V) B) : A ⊆ B := by
    intro p hp
    obtain ⟨q,hq⟩ := t.nonempty
    have e : p = V.empty := s.valid p hp
    have f : q = V.empty := t.valid q hq
    exact (f.trans e.symm) ▸ hq
  exact Set.Subset.antisymm (sub g h) (sub h g)

theorem normal_ground (cons : ConZFC) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ StandardApp W := by
  obtain ⟨W,h⟩ := Hull.countable_model cons
  obtain ⟨_,g,_⟩ := Forcing.generate (trivialOrder W) (p := W.empty) rfl
  exact ⟨_,extension_countable (trivialCode W) g,normalized (trivialCode W) g⟩

theorem tree_extension [Countable V.obj] (std : StandardApp V)
    (d : Kind) (Φ N p : V.obj) (hp : InternalTree.Condition V.toSets d Φ N p) :
    let P := InternalTree.order V.toSets d Φ N
    ∃ A : Presentation (V := V) P, ∃ G, p ∈ G ∧ ∃ g : Forcing.Generic P G,
      Countable (extension A g).obj ∧ StandardApp (extension A g) ∧
      (∀ x, ∃ t, (extension A g).Val (filterObj A g) (check A g t) x) ∧
      ∀ s φ, Formula.holds (extension A g).mem (g.name ∘ s) φ ↔
        Forcing.Seen G (Forcing.Forces P s φ) := by
  obtain ⟨A⟩ := tree_code std d Φ N
  obtain ⟨G,m,g,c,_,v,t⟩ := presented_extension A (p := p) hp
  exact ⟨A,G,m,g,c,normalized A g,v,t⟩

end IU11121.Extension
