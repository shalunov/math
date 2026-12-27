import CodedHeights1794

/-! The old coded branch yields an actual missed table on these same structural keys. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}
variable {A G U L : Obj.{u}}
def Coordinates.branchTable (l₀ : Coordinates X) (s₀ : Spaces.{u}) (K M G Z U W b H A : Obj.{u}) :=
  ∀ x : Tuple X, ∃ y ∈ K, Colored K M G Z U W b (l₀.site x) y ∧
    ∃ r ∈ s₀.reals, pairSet (l₀.site x) r ∈ A ∧ pairSet y r ∈ H

theorem Producer.coded_table (p : Producer V C R g e k)
    (s : SingularData V K M) (c : ColorBook V K M G Z U)
    (dom : FullSpaces (byNames V C g) omegaCode K (keys I) l₀.nodes l₀.ports s₀)
    (hx : l₀.nodes ∈ V) (hw : W ∈ V) (w : SetFunction l₀.nodes M W)
    (hb : b ∈ V) (hh : H ∈ byNames V C g) (code : SetFunction K s₀.reals H) :
    ∃ A ∈ s₀.outputs, l₀.branchTable s₀ K M G Z U W b H A := by
  have old := PSet.subset_iff.mp p.old
  obtain ⟨_,hf,f,m⟩ := c.table p.context.d s hx hw w hb
  obtain ⟨_,ha,t,r⟩ := p.context.compose_graph (old hx) (old s.ground) dom.reals
    (old hf) f hh code
  refine ⟨_,(dom.tableSet _ ha).mpr t,fun x => ?_⟩
  have h := l₀.node.inside x
  obtain ⟨_,hy,a⟩ := (f.2 _ h).1
  exact ⟨_,hy,(m _ h _ hy).mp a,r _ h _ hy a⟩


theorem Coordinates.lowAt.bound {x : Tuple X} (h : l₀.lowAt K Z i x)
    (fn : SetFunction l₀.ports K Z)
    (r : SetFunction (keys I) K t) (m : l₀.matchesAt K Z t x) : Box (keys I) i t := by
  intro z hz
  obtain ⟨_,ha,_,hb,e'⟩ := r.1 _ hz
  obtain ⟨j,ej⟩ := ((keys_enum _).all _).mp ha
  obtain ⟨_,hy,v,a⟩ := h j
  obtain ⟨_,hc,u,w⟩ := m j
  have ey := (fn.2 _ (l₀.port.inside _)).2 _ hc _ hy u v
  have eb := (r.2 _ ((keys_enum _).inside j)).2 _ hb _ hc
    ((PSet.Mem.congr_left (pairSet_congr ej (.refl _))).mp ((PSet.Mem.congr_left e').mp hz)) w
  exact ⟨_,ha,_,(PSet.Mem.congr_left (eb.trans ey)).mpr a,e'⟩


set_option maxHeartbeats 1500000 in
theorem Ground.coded_recover (d : Ground V) (s : SingularData V K M)
    (c : ColorBook V K M G Z U) (hc : C ∈ V) (hi : keys I ∈ V)
    (ha : s₀.args ∈ V) (args : ∀ t, t ∈ s₀.args ↔ SetFunction (keys I) K t)
    (hb : b ∈ V) (hj : j ∈ V) (cut : i ∈ K) (ht : t ∈ V)
    (w : SetFunction l₀.nodes M W)
    (f : SetFunction l₀.ports K F) (high : l₀.unboundedAt K M F W i)
    (read : l₀.reads C K j A H t F s₀) (table : l₀.branchTable s₀ K M G Z U W b H A) :
    ∃ S ∈ V, S ⊆ K ∧ (∀ y ∈ S, BoxImage C (keys I) s₀.args j i t y) ∧ UnionCode K Z U M S b := by
  have hk := s.ground
  have mv := d.trans hk s.short
  have iv := d.trans hk cut
  have hz := c.codes
  have hu := c.graph
  let good (y : Obj.{u}) := BoxImage C (keys I) s₀.args j i t y ∧
    ∃ z ∈ Z, pairSet z y ∈ U ∧ SafeStamp K M b z
  have fm : Formula V good := by unfold good BoxImage Box tag3 SafeStamp; ground_formula
  obtain ⟨S,hs,r⟩ := d.sep hk _ fm
  refine ⟨_,hs,PSet.subset_iff.mpr fun _ h => ((r _).mp h).1,fun _ h => ((r _).mp h).2.1,
    fun x hx => ?_⟩
  constructor
  · intro xb
    obtain ⟨_,hm,_,hy,mv',xy⟩ := c.starts.2 _ hx
    obtain ⟨z,y,ym,pt,lt',low⟩ := high _ hm
    obtain ⟨_,yk,⟨_,ym',pt',l,hl,stamp,e⟩,_,hr,ar,yr⟩ := table z
    obtain ⟨_,ha',mt,r₁⟩ := read z
    have box := low.bound f ((args _).mp ha') mt
    have eq := (w.2 _ (l₀.node.inside z)).2 _ ym _ ym' pt pt'
    have xl := (stamp.2 _ hx).mpr ⟨xb,_,(PSet.Mem.congr_right eq).mp lt',_,hy,mv',xy⟩
    have image := r₁ _ hr ar _ yk yr
    have safe : SafeStamp K M b l := fun _ h m => ((stamp.2 _ h).mp m).1
    exact ⟨_,hl,_,(r _).mpr ⟨yk,⟨_,ha',box,image⟩,_,hl,e,safe⟩,e,xl⟩
  · rintro ⟨_,h₁,_,h₂,m,n⟩
    obtain ⟨_,hy,e',safe⟩ := ((r _).mp h₂).2.2
    have eq := c.inj _ ((r _).mp h₂).1 _ h₁ _ hy m e'
    exact safe _ hx ((PSet.Mem.congr_right eq).mp n)


theorem Producer.coded_miss [Nonempty I] [Finite I] (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (count : PartitionCount V C R K) (cont : RealSize (byNames V C g) omegaCode K)
    (ho : omegaCode ∈ K) (hi : keys I ∈ V) (ht : l₀.ports ∈ V)
    (hx : l₀.nodes ∈ V) (he : l₀.edges ∈ V)
    (hw : W ∈ V) (w : SetFunction l₀.nodes M W) (unb : l₀.noMajorant V M W)
    (dom : FullSpaces (byNames V C g) omegaCode K (keys I) l₀.nodes l₀.ports s₀)
    (hj : J ∈ Q) (ha : A ∈ byNames V C g) (array : SetFunction J s₀.rules A) :
    ∃ a ∈ s₀.outputs, ¬l₀.Row s₀ K J A a := by
  have l := p.context
  have d := l.d
  have jv := d.trans q.ground hj
  have mv := d.trans s.ground s.short
  obtain ⟨_,_,c⟩ := (catalogue_iff s.ground).mp count
  obtain ⟨hu,args⟩ := d.finite_space hi s.ground (keys_enum _) p.old p.transitive
    dom.args dom.arguments
  obtain ⟨_,hv,pr⟩ := d.product jv hu
  obtain ⟨_,hb,code,_,hg,_,_,_,dec,test⟩ := p.coded_decision c s.short hi ht dom cont hv pr ha array
  obtain ⟨_,_,_,book⟩ := d.book s q cf
  obtain ⟨_,hr,_,miss⟩ := l.escape_branch s q c hi (s.finite_short d ho hi (keys_enum _))
    hj hu hv pr hg dec book.codes book.graph mv
  obtain ⟨a,h,table⟩ := p.coded_table s book dom hx hw w hr hb code
  refine ⟨_,h,fun row => ?_⟩
  obtain ⟨_,ij,_,hz,fn,read⟩ := test _ h row
  obtain ⟨_,ik,v⟩ := d.coded_high_slice s hi ht hx he hw unb hz fn
  obtain ⟨_,hs,sub,sm,t⟩ := d.coded_recover s book l.c hi hu args hr (d.trans jv ij) ik hg w fn v read table
  exact miss _ ij _ ik _ hs sub sm t



end IU1794.Extension.Internal.Ordinary.Total
end
