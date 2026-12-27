import IU11121Premeasure
/-! The constructed field, its generated sigma algebra and the
premeasure on the field, for every ground index object. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

def Premeasure (V : ZFCModel.{0}) (x c f : V.obj) :=
  V.sub c (V.power x) ∧ V.mem x c ∧ V.mem V.empty c ∧
  (∀ a d t, V.mem a c → V.mem d c → Diff V.toSets a d t → V.mem t c) ∧
  (∀ a d t, V.mem a c → V.mem d c → UnionOf V.toSets a d t → V.mem t c) ∧
  (∃ r, V.Map f c r) ∧
  (∀ a, V.mem a c → Cut V.toSets (V.app f a)) ∧
  V.app f V.empty = V.empty ∧ UnitOne V.toSets (V.app f x) ∧
  (∀ a d t, V.mem a c → V.mem d c → Disjoint V.toSets a d → UnionOf V.toSets a d t →
    Add V.toSets (V.app f a) (V.app f d) (V.app f t)) ∧
  ∀ p a, V.Map p V.omega c → Inc V.toSets p → UnionSeq V.toSets p a → V.mem a c →
    ∀ q, V.mem q (V.app f a) ↔ ∃ n, V.mem n V.omega ∧ V.mem q (V.app f (V.app p n))

theorem premeasure (sp : Space V j x) (l : Ledger V j x c f) : Premeasure V x c f :=
  ⟨fun a h => (V.laws.power_spec _ _).mpr ((l.1 a).mp h).1,
   (l.1 _).mpr (local_full V j x),(l.1 _).mpr (local_empty V j x),
   fun _ _ _ h g dif => (l.1 _).mpr (local_diff ((l.1 _).mp h) ((l.1 _).mp g) dif),
   fun _ _ _ h g un => (l.1 _).mpr (local_cup ((l.1 _).mp h) ((l.1 _).mp g) un),
   l.2.1,fun a h => score_cut (l.2.2 a h),(norm sp l).1,(norm sp l).2,
   fun _ _ _ => score_add sp l,fun _ _ => score_continuous sp l⟩

theorem field_product (V : ZFCModel.{0}) (k : V.obj) :
    ∃ j x b c f, ProdSet V.toSets k V.omega j ∧ Algebra V j x b ∧
      Generated V.toSets x b (fun a => V.mem a c) ∧
      Ledger V j x c f ∧ Premeasure V x c f ∧
      (∀ u a d e t, FiniteSubset V.toSets u j → V.Map a u V.two → V.Map d u V.two →
        Cylinder V.toSets x u a e → Cylinder V.toSets x u d t → V.app f e = V.app f t) ∧
      (∀ e, V.mem e b ↔ Factor V j x b e) ∧
      ∀ p, V.Map p V.omega b → ∃ s y l g q, V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y l ∧
        Meas V.toSets x b y l g ∧ Restricts V x s g ∧ V.Map q V.omega l ∧
        ∀ n, V.mem n V.omega → Pre V.toSets x g (V.app q n) (V.app p n) := by
  obtain ⟨j,x,b,pr,alg⟩ := build_at V k
  obtain ⟨c,f,l⟩ := ledger V j x
  obtain ⟨_,_,fac,rfl⟩ := factor_algebra alg
  refine ⟨j,x,_,c,f,pr,alg,field_gen alg l.1,l,premeasure alg.1 l,
    fun _ _ _ _ _ => uniform alg.1 l,fac,?_⟩
  intro p m
  obtain ⟨s,y,d,g,q,_,_,sj,sm,al,mg,rg,mq,h,_⟩ := sequence_readout alg m
  exact ⟨s,y,d,g,q,sj,sm,al,mg,rg,mq,h⟩

theorem finite_coordinates (alg : Algebra V j x b) (fin : FiniteSet V j) (h : FieldOf V j x c) :
    b = c := by
  apply V.laws.ext
  intro e
  refine ⟨fun m => (h _).mpr ⟨(V.laws.power_spec _ _).mp (alg.2.1.1 _ m),j,
    ⟨fun _ k => k,fin⟩,?_⟩,fun m => local_event alg ((h _).mp m)⟩
  intro r t rx tx q
  have mr := (alg.1 _).mp rx
  have mt := (alg.1 _).mp tx
  have eq := V.map_ext mr mt (fun i hi => map_at mr ((q i _ hi).mpr (mt.2 _ hi).2))
  rw [eq]

theorem finite_probability (alg : Algebra V j x b) (fin : FiniteSet V j)
    (l : Ledger V j x c f) : Probability V.toSets x b f := by
  obtain rfl := finite_coordinates alg fin l.1
  exact ⟨alg.2.1,l.2.1,fun a h => score_cut (l.2.2 a h),(norm alg.1 l).1,(norm alg.1 l).2,
    fun _ _ _ => score_add alg.1 l,fun _ _ m inc un =>
      score_continuous alg.1 l m inc un (alg.2.1.2.2.2 _ _ m un)⟩

theorem empty_product (V : ZFCModel.{0}) :
    ∃ j x b f, FairProduct V.toSets V.empty j x b f := by
  obtain ⟨x,b,h⟩ := build V V.empty
  obtain ⟨c,f,l⟩ := ledger V V.empty x
  have pr : ProdSet V.toSets V.empty V.omega V.empty := fun z =>
    iff_of_false (V.laws.empty_spec z) fun ⟨_,_,m,_,_⟩ => V.laws.empty_spec _ m
  exact ⟨_,_,_,_,pr,h.1,h.2,finite_probability h (finite_zero V V.empty).2 l,
    fun _ _ _ _ _ => uniform h.1 l⟩

theorem empty_random (V : ZFCModel.{0}) [Countable V.obj] :
    ∃ B : ZFCModel.{0}, Countable B.obj ∧ ∃ E : RandomOver V B V.empty,
      FairProduct V.toSets V.empty E.bits E.space E.events E.ν := by
  obtain ⟨j,x,b,f,h⟩ := empty_product V
  obtain ⟨B,ct,E,eq1,eq2,eq3,eq4,_⟩ := Extension.native_product h
  exact ⟨B,ct,E,by rwa [eq1,eq2,eq3,eq4]⟩

end
end IU11121.ProductSpace

