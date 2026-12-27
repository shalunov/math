import IU611Project

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {C R U X Y : N.obj} {u : M.obj}

def ProductWorld (J : Inclusion N M) (c r : M.obj) (C R U X Y : N.obj) [ZF N] :=
  ∃ A S G T, BadSet N C R U A ∧ OD N U U A ∧ N.mem X A ∧ N.mem Y A ∧
    Conditions N U A S ∧ N.mem A S ∧ Grid N R S G ∧ AllDense N G T ∧
    (∃ W, N.mem W G ∧ Product N A A W) ∧
    SmallUp J S ∧ SmallUp J G ∧ SmallUp J T ∧ Both M c r (J.up G) ∧
    ∀ W, N.mem W G →
      ∃ f x y, GenericChain M (J.up G) (J.up T) (J.up W) f ∧ Coordinates J S f ∧ Resolves M f ∧ Limits M c f x y

theorem productWorld (J : Inclusion N M) (ad : ADPlus M) (hc : Cantor M c)
    (rel : Restricts J c r C R) (e : EquivalenceOn N C R)
    (od : OD N U U R) (tw : Twin N C R U X Y) (cl : LocalClosure J C) :
    ProductWorld J c r C R U X Y := by
  obtain ⟨A,k,oa⟩ := badSetExists rel.1 od
  have xa := (k _).mpr ⟨Y,tw⟩
  have ya := (k _).mpr ⟨X,tw.2.1,tw.1,fun m => tw.2.2.1 (e.2.2.1 _ _ tw.2.1 tw.1 m),
    fun _ l g => (tw.2.2.2 _ l g).symm⟩
  obtain ⟨S,h⟩ := conditionsExist U A
  have as' := (h A).mpr ⟨fun _ l => l,fun l => zn.empty_spec _ (l ▸ xa),oa⟩
  obtain ⟨V,v⟩ := productExists C C
  obtain ⟨G,l,gv⟩ := gridExists k h v
  obtain ⟨T,d,tg⟩ := allDenseExists G
  obtain ⟨W,w⟩ := productExists A A
  have wg := (l _).mpr ⟨_,_,as',as',⟨_,_,xa,xa,e.2.1 _ tw.1⟩,w⟩
  have sm : SmallUp J S := by
    apply SmallUp.sub J (cl.2.1 _ cl.1)
    exact fun _ m => (zn.power_spec ..).mpr (conditionReal k h m)
  have sg := SmallUp.sub J (cl.2.1 _ (cl.2.2 _ _ cl.1 v)) gv
  have st := SmallUp.sub J (cl.2.1 _ sg) tg
  exact ⟨_,_,_,_,k,oa,xa,ya,h,as',l,d,⟨_,wg,w⟩,sm,sg,st,bothUp J rel e od k h l,
    fun _ hw => by
      obtain ⟨_,_,_,ch,res,lim⟩ := everyLocalStart J ad hc rel e od k h l d sg st hw
      exact ⟨_,_,_,ch,coordinates J rel.1 e od k h l d ch,res,lim⟩⟩

def OnDegree (M : Sets.{u}) [ZF M] (c r u x y : M.obj) (o : Tape M) :=
  LocalPair M c r u x y (IU823FO.degree o) ∧ LocalPair M c r u x y o.v ∧
  ∀ t, ∀ w : Seed M u (IU823FO.degree o) t,
    let N := model w.2.1
    let J := inc w.2.1
    let U : N.obj := ⟨u,w.param⟩
    (∀ v, Seed M u o.v v → Inner M t = Inner M v) ∧
    (∀ V : N.obj, OD M u o.v (J.up V)) ∧
    ∃ C R X Y, J.up X = x ∧ J.up Y = y ∧ Restricts J c r C R ∧
      EquivalenceOn N C R ∧ DescribesRelation N U C R ∧
      @OD N (modelZF w.2.1) U U R ∧ @Twin N (modelZF w.2.1) C R U X Y ∧
      @ProductWorld M N J c r C R U X Y (modelZF w.2.1)

theorem onDegree (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r)
    (h : ReadsGraph M c r u d b l f n) (hx : M.mem x c) (hy : M.mem y c)
    (ne : ¬ M.atPair r x y) {o : Tape M} (pair : LocalPair M c r u x y (IU823FO.degree o)) :
    OnDegree M c r u x y o := by
  have hu := h.1.1
  refine ⟨pair,?_,?_⟩
  · obtain ⟨_,w⟩ := tcExists (M.pair u (IU823FO.degree o))
    obtain ⟨_,s⟩ := tcExists (M.pair u o.v)
    exact localPair hc e h hx hy ne (shiftBlind (pairBlind pair) w s (degreeHierarchy hu w s))
  intro t w
  obtain ⟨C,R,X,Y,m,k,rel,eq,_,dec,od,tw,_⟩ := pair t w
  haveI : ZF (model w.2.1) := modelZF _
  exact ⟨fun _ v => degreeHierarchy hu w v,fun V => localOD hu w V.property,
    C,R,X,Y,m,k,rel,eq,dec,od,tw,productWorld _ ad hc rel eq od tw (localClosure ad.ad hu w rel.1)⟩

def FusionGap (M : Sets.{u}) [ZF M] (c r : M.obj) :=
  ∃ u d b l f n, ReadsGraph M c r u d b l f n ∧ DescribesRelation M u c r ∧
    OD M u u r ∧ ∃ x y, M.mem x c ∧ M.mem y c ∧ ¬ M.atPair r x y ∧
      ∃ a : Tape M, ∀ o : Tape M, IU823FO.TLe a o → OnDegree M c r u x y o

theorem fusionGap (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r)
    (h : CodedFailure M c r) : FusionGap M c r := by
  obtain ⟨_,_,_,_,_,_,k,desc,od,_,_,hx,hy,ne,_,l⟩ := h
  exact ⟨_,_,_,_,_,_,k,desc,od,_,_,hx,hy,ne,_,fun _ b => onDegree ad hc e k hx hy ne (l _ b)⟩

end IU611.Hjorth
