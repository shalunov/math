import IU13BWBounded

/-! A ground graph and a name table determine a set in the extension.
Test all earlier names to exclude spurious witnesses from high levels. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU13B1.Large.Emb.Eval
variable {E : ZFCModel.{0}} {T W B d c X Y Z : E.obj}

def Decode (E : ZFCModel.{0}) (T W B d y : E.obj) :=
  ∃ a S u, E.mem a d ∧ E.atPair W a S ∧ E.mem u S ∧ Value E T u y ∧ Child E T B u ∧
    ∀ i U v, E.mem i a → E.atPair W i U → E.mem v U → Value E T v y → Child E T B v

theorem internal_decode (E : ZFCModel.{0}) (T W B d : E.obj) :
    ∃ U, ∀ y, E.mem y U ↔ Decode E T W B d y := by
  obtain ⟨K,h⟩ := range_of_values E (E.sUnion (E.sUnion (E.sUnion W))) T
  obtain ⟨U,q⟩ := E.cut K (push T (push W (push B (E.env d))))
    (fun s => Decode E (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold Decode Child; repeat first | apply IU13B1.Large.Emb.Eval.dValue | apply D.atom | apply D.atPair | apply D.both | apply D.imp | apply D.every | apply D.some)
  change ∀ y, E.mem y U ↔ E.mem y K ∧ Decode E T W B d y at q
  refine ⟨U,fun y => (q _).trans ⟨And.right,fun p => ⟨(h _).mpr ?_,p⟩⟩⟩
  obtain ⟨a,S,u,_,e,b,v,_⟩ := p
  exact ⟨u,(E.laws.union_spec _ _).mpr ⟨S,second e,b⟩,v⟩

theorem decode_on (o : E.Ordinal d) (cd : E.mem c d) (m : E.atPair W c X)
    (early : ∀ i S, E.mem i (E.succ c) → E.atPair W i S → E.sub S X)
    (cover : Covers E T X Z)
    (matchNames : ∀ u, E.mem u X → ∀ y, Value E T u y → (E.mem y Y ↔ Child E T B u)) :
    ∀ y, E.mem y Z → (Decode E T W B d y ↔ E.mem y Y) := by
  intro y yz
  constructor
  · rintro ⟨a,S,u,ad,r,l,v,p,h⟩
    by_cases ca : E.mem c a
    · obtain ⟨t,b,w⟩ := cover y yz
      exact (matchNames t b y w).mpr (h c X t ca m b w)
    · have ac := (E.mem_succ c a).mpr (by
        rcases o.2.2 _ _ ad cd with e|e|e
        · exact .inr e
        · exact .inl e
        · contradiction)
      exact (matchNames u (early _ _ ac r _ l) _ v).mpr p
  · intro hy
    obtain ⟨u,h,v⟩ := cover _ yz
    refine ⟨c,X,u,cd,m,h,v,(matchNames _ h _ v).mp hy,?_⟩
    intro i S z ic a b k
    exact (matchNames z (early _ _ (IU13B1.Large.below_top ic) a _ b) _ k).mp hy

end IU13B1.SmallNames
