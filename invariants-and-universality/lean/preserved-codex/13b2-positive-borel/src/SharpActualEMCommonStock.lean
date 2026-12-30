import SharpActualEMCommon

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 52000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U P : V.obj}

private def emCommonMap (V : ZFCModel.{0}) (U f w : V.obj) (val : V.obj → Prop) : Prop :=
  (∀ z, V.mem z f → ∃ i, V.mem i w ∧ ∃ y, V.mem y U ∧ val y ∧ z = V.ordered i y) ∧
  ∀ i, V.mem i w → ∃ y, V.mem y U ∧ val y ∧ V.atPair f i y ∧
    ∀ z, V.mem z U → V.atPair f i z → z = y

private theorem emCommonMap_iff (tr : V.isTrans U) {f w B : V.obj} {val : V.obj → Prop}
    (fu : V.mem f U) (v : ∀ y, val y ↔ V.mem y B) :
    emCommonMap V U f w val ↔ V.Map f w B := by
  have bound {x y : V.obj} (h : V.atPair f x y) := (emGD.parts tr (tr _ fu _ h)).2
  constructor
  · rintro ⟨all,one⟩
    have rel : V.Rel w B f (V.atPair f) := by
      refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
      intro z zf
      obtain ⟨i,iw,y,_,vy,e⟩ := all _ zf
      exact ⟨i,y,iw,(v _).mp vy,e⟩
    refine (rel.map ?_).1
    intro i iw
    obtain ⟨y,_,vy,h,k⟩ := one _ iw
    exact ⟨y,(v _).mp vy,h,fun z _ r => k z (bound r) r⟩
  · intro m
    constructor
    · intro z zf
      obtain ⟨i,iw,rfl⟩ := m.1 _ zf
      exact ⟨_,iw,_,bound (m.2 _ iw).2,(v _).mpr (m.2 _ iw).1,rfl⟩
    · exact fun _ iw => ⟨_,bound (m.2 _ iw).2,(v _).mpr (m.2 _ iw).1,(m.2 _ iw).2,
        fun _ _ h => (map_at m h).symm⟩

private def emCommonGrammar (V : ZFCModel.{0}) (U w child masks eight nilSlot e k : V.obj) : Prop :=
  emCommonMap V U e w (fun Y => ∀ p, V.mem p Y → ∃ u, V.mem u w ∧ ∃ v, V.mem v w ∧ p = V.ordered u v) ∧
  emCommonMap V U k w (fun y => V.mem y w) ∧
  (∀ t, V.mem t child → ∀ u, V.mem u U → ∀ v, V.mem v U → ∀ n, V.mem n U →
    ∀ m, V.mem m U → sharpTagAt V e t u v → V.atPair k u n → V.atPair k v m → V.mem m n) ∧
  (∀ t, V.mem t w → ∀ u, V.mem u U → ∀ v, V.mem v U → ∀ z, V.mem z U →
    sharpTagAt V e t u v → sharpTagAt V e t u z → v = z) ∧
  (∀ i, V.mem i w → ∃ m, V.mem m masks ∧ ∀ t, V.mem t w →
    ((∃ j, V.mem j U ∧ sharpTagAt V e t i j) ↔ V.mem t m)) ∧
  ∃ b, V.mem b w ∧
    (∀ t, V.mem t U → ∀ u, V.mem u U → ∀ v, V.mem v U →
      sharpTagAt V e t u v → V.mem t eight ∧ V.mem u b ∧ V.mem v b) ∧
    ∀ i, V.mem i w → ¬ V.mem i b → V.atPair k i nilSlot

private theorem emCommonGrammarD {V : ZFCModel.{0}}
    (w child masks eight nilSlot e k : Nat) :
    emCommon V (fun U s => emCommonGrammar V U (s w) (s child) (s masks) (s eight) (s nilSlot) (s e) (s k)) := by
  unfold emCommonGrammar emCommonMap
  emCommonD

private theorem emCommonGrammar_iff (tr : V.isTrans U) (p : V.Product V.omega V.omega P)
    {e k : V.obj} (eu : V.mem e U) (ku : V.mem k U) :
    emCommonGrammar V U V.omega (sharpChildrenTags V) (sharpLiteralMasks V) (sharpTag V 8) V.empty e k ↔
      V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧
      sharpParserRanks V (sharpChildrenTags V) e k ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧ sharpEMPadded V e k := by
  have data (Y : V.obj) :
      (∀ z, V.mem z Y → ∃ u, V.mem u V.omega ∧ ∃ v, V.mem v V.omega ∧ z = V.ordered u v) ↔
        V.mem Y (V.power P) := by
    rw [V.laws.power_spec]
    constructor
    · intro h z zy
      obtain ⟨u,uo,v,vo,rfl⟩ := h _ zy
      exact (p _).mpr ⟨u,v,uo,vo,rfl⟩
    · intro h z zy
      obtain ⟨u,v,uo,vo,rfl⟩ := (p _).mp (h _ zy)
      exact ⟨u,uo,v,vo,rfl⟩
  have tag {t u v : V.obj} (h : sharpTagAt V e t u v) :
      V.mem t U ∧ V.mem u U ∧ V.mem v U := by
    obtain ⟨Y,r,h⟩ := h
    obtain ⟨tu,yu⟩ := emGD.parts tr (tr _ eu _ r)
    exact ⟨tu,emGD.parts tr (tr _ yu _ h)⟩
  have bound {x y : V.obj} (h : V.atPair k x y) := (emGD.parts tr (tr _ ku _ h)).2
  unfold emCommonGrammar
  rw [emCommonMap_iff tr eu data,emCommonMap_iff tr ku (B := V.omega) (fun _ => Iff.rfl)]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨r,g,m,b,bo,h,tail⟩
    refine ⟨fun t u v x y ht a d f => r t ht u (tag a).2.1 v (tag a).2.2 x (bound d)
      y (bound f) a d f,⟨fun t u v z ht a d =>
      g t ht u (tag a).2.1 v (tag a).2.2 z (tag d).2.2 a d,?_⟩,
      b,bo,fun t u v a => h t (tag a).1 u (tag a).2.1 v (tag a).2.2 a,tail⟩
    intro i io
    obtain ⟨M,hm,read⟩ := m i io
    exact ⟨M,hm,fun t to' => (show (∃ j, sharpTagAt V e t i j) ↔
      (∃ j, V.mem j U ∧ sharpTagAt V e t i j) from
        ⟨fun ⟨j,a⟩ => ⟨j,(tag a).2.2,a⟩,fun ⟨j,_,a⟩ => ⟨j,a⟩⟩).trans (read _ to')⟩
  · rintro ⟨r,⟨g,m⟩,b,bo,h,tail⟩
    refine ⟨fun t ht u _ v _ n _ l _ => r t u v n l ht,fun t ht u _ v _ z _ => g t u v z ht,
      ?_,b,bo,fun t _ u _ v _ => h t u v,tail⟩
    intro i io
    obtain ⟨M,hm,read⟩ := m i io
    exact ⟨M,hm,fun t to' => (show (∃ j, V.mem j U ∧ sharpTagAt V e t i j) ↔
      (∃ j, sharpTagAt V e t i j) from
        ⟨fun ⟨j,_,a⟩ => ⟨j,a⟩,fun ⟨j,a⟩ => ⟨j,(tag a).2.2,a⟩⟩).trans (read _ to')⟩

private def emCommonStockTest (V : ZFCModel.{0}) (U z w child masks : V.obj) : Prop :=
  ∃ eight, V.mem eight U ∧ ∃ zero, V.mem zero U ∧
  eight = sharpTag V 8 ∧ zero = V.empty ∧
  ∃ e, V.mem e U ∧ ∃ k, V.mem k U ∧ ∃ i, V.mem i w ∧ ∃ g, V.mem g U ∧
    g = V.ordered e k ∧ z = V.ordered g i ∧ emCommonGrammar V U w child masks eight zero e k

private theorem emCommonStockDef (V : ZFCModel.{0}) :
    emCommon V (fun U s => emCommonStockTest V U (s 0) (s 1) (s 2) (s 3)) := by
  unfold emCommonStockTest
  repeat first | apply emCommonGrammarD | apply emCommon.numeral | apply emCommon.emptyEq
               | apply emCommon.orderedEq | apply emCommon.both | apply emCommon.some
               | apply emCommon.someMem

/-- The stock formula uses only omega, the child tags and the masks.
Its two numerical constants are defined inside each transitive level. -/
theorem sharp_actual_em_common_stock (V : ZFCModel.{0}) :
    ∃ φ : Formula, ∀ U P C, V.isTrans U → V.mem V.omega U →
      V.mem (sharpChildrenTags V) U → V.mem (sharpLiteralMasks V) U →
      V.Product V.omega V.omega P → sharpEMPaddedCodes V P C →
      ∀ z, V.mem z U →
      (sharpClassSat V.mem (fun x => V.mem x U)
        (push z (push V.omega (push (sharpChildrenTags V) (V.env (sharpLiteralMasks V))))) φ ↔
        V.mem z C) := by
  obtain ⟨φ,sat⟩ := emCommonStockDef V
  refine ⟨φ,?_⟩
  intro U P C tr wu child masks p stock z zu
  refine (sat _ tr _ ?_).trans ?_
  · intro n
    rcases n with _|_|_|n
    · exact zu
    · exact wu
    · exact child
    · exact masks
  change emCommonStockTest V U z V.omega (sharpChildrenTags V) (sharpLiteralMasks V) ↔ V.mem z C
  rw [stock]
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,e,eu,k,ku,i,io,_,_,rfl,eq,h⟩
    obtain ⟨me,mk,r,g,pad⟩ := (emCommonGrammar_iff tr p eu ku).mp h
    exact ⟨e,k,i,me,mk,io,eq,r,g,pad⟩
  · rintro ⟨e,k,i,me,mk,io,rfl,r,g,pad⟩
    have gu := (emGD.parts tr zu).1
    obtain ⟨eu,ku⟩ := emGD.parts tr gu
    exact ⟨_,tr _ wu _ (emCompiler_sharp_tag_natural V 8),_,tr _ wu _ V.laws.infinity.1.1,
      rfl,rfl,e,eu,k,ku,i,io,_,gu,rfl,rfl,(emCommonGrammar_iff tr p eu ku).mpr ⟨me,mk,r,g,pad⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
