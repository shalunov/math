import IU611MartinPacketDown

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

theorem formulaRead (tree : SyntaxTree M d b l f n) (g : TreeParameter M u d b l f n)
    (e : Evaluation M d b l f n w v) :
    (AcceptFormula M u w ↔ M.mem M.empty v) ∧ (Accepts M u w ↔ M.mem M.empty v) := by
  have gr := tree.2.2.2.2.2.2.2.1
  have read : Accepts M u w ↔ M.mem M.empty v := by
    refine ⟨?_,fun k => ⟨_,_,_,_,_,_,tree.1,g,e,k⟩⟩
    rintro ⟨_,_,_,_,_,_,o,h,p,m⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := g.unique tree.1 o h
    obtain rfl := evaluationUnique tree e p
    exact m
  refine ⟨⟨?_,fun k => ⟨_,_,_,_,_,_,tree.1,g,gr,(F.evaluationH gr).mpr e,k⟩⟩,read⟩
  rintro ⟨_,_,_,_,_,_,o,h,g',p,m⟩
  exact read.mp ⟨_,_,_,_,_,_,o,h,(F.evaluationH g').mp p,m⟩

theorem ReadsGraph.defines (hc : Cantor M c) (sq : Square M r c)
    (h : ReadsGraph M c r u d b l f n) : DescribesRelation M u c r ∧ RelativeOD M u u r := by
  have corr (x y w) (hx : M.mem x c) (hy : M.mem y c) (q : Zip M x y w) :
      AcceptFormula M u w ↔ M.atPair r x y := by
    obtain ⟨_,ev⟩ := evaluationExists h.2.2 w
    exact (formulaRead h.2.2 h.2.1.tree ev).1.trans (h.correct hx hy q ev)
  have desc : DescribesRelation M u c r := by
    intro t
    constructor
    · intro m
      obtain ⟨_,_,hx,hy,rfl⟩ := sq _ m
      obtain ⟨_,l⟩ := zipExists ((hc _).mp hx) ((hc _).mp hy)
      exact ⟨_,_,_,hx,hy,rfl,l,(corr _ _ _ hx hy l).mpr m⟩
    rintro ⟨_,_,_,hx,hy,rfl,l,k⟩
    exact (corr _ _ _ hx hy l).mp k
  let P := fun y => ∃ c, Cantor M c ∧ DescribesRelation M u c y
  let E := Frame.fixed M u
  have hu : Var E (fun _ => u) := ⟨1,fun _ => rfl⟩
  have hy : Var E id := ⟨0,fun _ => rfl⟩
  have dp : Pure E P := by unfold P Cantor;repeat' first | apply Pure.describesRelation | pureStep
  refine ⟨desc,reflectOD dp (fun y => ?_)⟩
  constructor
  · rintro ⟨_,k,l⟩
    obtain rfl := z.ext _ _ (fun i => (hc i).trans (k i).symm)
    exact z.ext _ _ (fun i => (l i).trans (desc i).symm)
  rintro rfl
  exact ⟨_,hc,desc⟩

theorem ReadsGraph.restrict (h : ReadsGraph M c r u d b l f n) (ht : M.isTrans t)
    (hu : Inner M t u) {C R : (model ht).obj} (k : Restricts (inc ht) c r C R) :
    ∃ D' T L' F' G, ReadsGraph (model ht) C R ⟨u,hu⟩ D' T L' F' G ∧
      (inc ht).up D' = d ∧ (inc ht).up T = b ∧ (inc ht).up L' = l ∧ (inc ht).up F' = f ∧
      (inc ht).up G = n := by
  let N := model ht
  haveI : ZF N := modelZF ht
  let J := inc ht
  obtain ⟨od,hb,hl,hf,hn⟩ := h.2.1.inside ht hu h.2.2.1
  have inner : SyntaxTree N ⟨d,od⟩ ⟨b,hb⟩ ⟨l,hl⟩ ⟨f,hf⟩ ⟨n,hn⟩ :=
    treeDown (j:=J) h.2.2 (graphBack (J:=J) h.2.2.2.2.2.2.2.2.2.1)
  have pkt : Packet N ⟨u,hu⟩ ⟨d,od⟩ ⟨b,hb⟩ ⟨l,hl⟩ ⟨f,hf⟩ ⟨n,hn⟩ :=
    packetDown ht h.2.2.1 h.2.1
  refine ⟨_,_,_,_,_,⟨⟨ordinalsDown ht h.1.1,?_⟩,pkt,inner⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro x y hx hy w zw
  obtain ⟨v,ev⟩ := evaluationExists inner w
  rw [(formulaRead inner pkt.tree ev).2,←J.mem,J.empty,k.2.2.2 _ _ hx hy]
  exact h.correct ((k.2.2.1 _).mp hx) ((k.2.2.1 _).mp hy)
    (zipUp (J:=J) ((k.1 _).mp hx) ((k.1 _).mp hy) zw)
    (evaluationUp (J:=J) inner.2.2.2.2.2.2.2.1 ev)

end IU611.Martin
