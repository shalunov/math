import IU11121Separate
/-! A constructed ground candidate on the exact generated algebra.
Additivity and increasing continuity below have an explicit Opens
restriction. No claim of Probability on the entire algebra is made. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

def Construction (V : ZFCModel.{0}) (k j x b c f g : V.obj) :=
  ProdSet V.toSets k V.omega j ∧ Algebra V j x b ∧ Generated V.toSets x b (fun e => V.mem e c) ∧
  Ledger V j x c f ∧ Premeasure V x c f ∧ ExtensionMap V b c f g ∧
  (∀ a, V.mem a c → V.app g a = V.app f a) ∧
  (∀ a, V.mem a b → Cut V.toSets (V.app g a)) ∧
  V.app g V.empty = V.empty ∧ UnitOne V.toSets (V.app g x) ∧
  (∀ a d, V.mem a b → V.mem d b → V.sub a d → V.sub (V.app g a) (V.app g d)) ∧
  (∀ u a d e t, FiniteSubset V.toSets u j → V.Map a u V.two → V.Map d u V.two →
    Cylinder V.toSets x u a e → Cylinder V.toSets x u d t →
    V.app g e = V.app g t ∧ V.app g e ≠ V.empty) ∧
  (∀ a d t, Opens V c a → Opens V c d → Disjoint V.toSets a d → UnionOf V.toSets a d t →
    Add V.toSets (V.app g a) (V.app g d) (V.app g t)) ∧
  (∀ p a, V.Map p V.omega b → Inc V.toSets p → UnionSeq V.toSets p a →
    (∀ i, V.mem i V.omega → Opens V c (V.app p i)) →
    ∀ q, V.mem q (V.app g a) ↔ ∃ n, V.mem n V.omega ∧ V.mem q (V.app g (V.app p n))) ∧
  (∀ e, V.mem e b ↔ Factor V j x b e) ∧
  ∀ p, V.Map p V.omega b → ∃ s y d h q, V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y d ∧
    Meas V.toSets x b y d h ∧ Restricts V x s h ∧ V.Map q V.omega d ∧
    ∀ n, V.mem n V.omega → Pre V.toSets x h (V.app q n) (V.app p n)

theorem internal_product (V : ZFCModel.{0}) (k : V.obj) :
    ∃ j x b c f g, Construction V k j x b c f g := by
  obtain ⟨j,x,b,c,f,pr,alg,gen,l,pre,eq,fac,seq⟩ := field_product V k
  obtain ⟨_,mf⟩ := l.2.1
  obtain ⟨g,ext⟩ := outer_map (V := V) b mf
  have normal (a) (ha : V.mem a c) :=
    outer_extends alg.1 l ha (ext.2 a (gen.2.1 a ha))
  refine ⟨j,x,b,c,f,g,pr,alg,gen,l,pre,ext,normal,
    fun a h => outer_cut l (ext.2 a h) ((V.laws.power_spec x a).mp (alg.2.1.1 _ h)),
    (normal _ ((l.1 _).mpr (local_empty V j x))).trans (norm alg.1 l).1,?_,
    fun _ _ ha hd => outer_mono (ext.2 _ ha) (ext.2 _ hd),?_,?_,
    fun _ _ => opens_continuity alg l ext,fac,seq⟩
  · rw [normal _ ((l.1 _).mpr (local_full V j x))]
    exact (norm alg.1 l).2
  · intro u a d e t fin ma md ze zt
    obtain ⟨y,sy⟩ := V.map_space u V.two
    obtain ⟨he,_,ne⟩ := cylinder_value alg.1 l fin ma ze sy
    have ht := (cylinder_value alg.1 l fin md zt sy).1
    rw [normal _ he,normal _ ht]
    exact ⟨eq _ _ _ _ _ fin ma md ze zt,ne⟩
  · intro a d t oa od dis un
    have member := fun {e : V.obj} (h : Opens V c e) => ext.2 e (opens_event alg l.1 h)
    exact opens_add alg.1 l oa od dis un (member oa) (member od) (member (opens_union l.1 oa od un))

theorem common_ground (cons : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧
      (∀ k, ∃ j x b c f g, Construction V k j x b c f g) ∧
      ∃ B : ZFCModel.{0}, Countable B.obj ∧ ∃ E : RandomOver V B V.empty,
        FairProduct V.toSets V.empty E.bits E.space E.events E.ν := by
  obtain ⟨W,h,_,_,_,_⟩ := Extension.native_reduction cons
  exact ⟨W,h,internal_product W,empty_random W⟩

end
end IU11121.ProductSpace

