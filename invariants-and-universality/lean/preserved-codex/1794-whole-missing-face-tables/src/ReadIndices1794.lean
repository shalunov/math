import CoveringArray1794

/-! The filter selects one actual value of each indexed partition. The whole reading graph belongs to the extension. -/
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

theorem Context.read_total (l : Context V C R g e k) (c : Catalogue V C R K D E)
    (hi : i ∈ K) : (∃ y ∈ K, ReadIndex D E g i y) ∧
      ∀ y ∈ K, ∀ z ∈ K, ReadIndex D E g i y → ReadIndex D E g i z → y.Equiv z := by
  have hc := l.c
  have hk := c.colors
  obtain ⟨W,hw,iw⟩ := (c.func.2 _ hi).1
  have d := (c.part l.d hw).2.1
  have wv := l.d.trans c.parts hw
  have fm : Formula V (fun p => ∃ y ∈ K, pairSet p y ∈ W) := by ground_formula
  obtain ⟨Z,hz,u⟩ := l.d.sep hc _ fm
  constructor
  · obtain ⟨_,hp,t⟩ := l.gen.2.2.2.2 Z hz (PSet.subset_iff.mpr fun _ h => ((u _).mp h).1)
      (fun _ h => by
        obtain ⟨_,a,b,c⟩ := d.2.2 _ h
        exact ⟨_,a,(u _).mpr ⟨a,c⟩,b⟩)
    obtain ⟨_,hy,e'⟩ := ((u _).mp t).2
    exact ⟨_,hy,_,hw,iw,_,hp,e'⟩
  · rintro y hy z hz ⟨_,ha,ia,_,hp,py⟩ ⟨_,hb,ib,_,hq,qz⟩
    obtain ⟨_,hr,rp,rq⟩ := l.gen.2.2.2.1 _ hp _ hq
    have inc := PSet.subset_iff.mp l.gen.1
    exact d.1 _ (inc hr) _ hy _ hz
      (d.2.1 _ (inc hp) _ hy ((PSet.Mem.congr_right ((c.func.2 _ hi).2 _ ha _ hw ia iw)).mp py)
        _ (inc hr) rp)
      (d.2.1 _ (inc hq) _ hz ((PSet.Mem.congr_right ((c.func.2 _ hi).2 _ hb _ hw ib iw)).mp qz)
        _ (inc hr) rq)

theorem Bound.indexTest (l : Bound V C R g e k T S) :
    Test V C g T k (fun v => ∃ u ∈ v 0, ∃ i ∈ u, ∃ y ∈ u,
      (v 0).Equiv (pairSet i y) ∧ ReadIndex (v 1) (v 2) (v 3) i y) :=
  l.someTest 0 4 (l.someTest 4 5 (l.someTest 4 6 (l.andTest (l.pairTest 0 5 6)
    (l.someTest 1 7 (l.andTest (l.edgeTest 2 5 7) (l.someTest 3 8 (l.edgeTest 7 8 6)))))))

theorem Producer.index_graph (p : Producer V C R g e k) (c : Catalogue V C R K D E) :
    ∃ F ∈ byNames V C g, SetFunction K K F ∧
      ∀ i ∈ K, ∀ y ∈ K, pairSet i y ∈ F ↔ ReadIndex D E g i y := by
  have old := PSet.subset_iff.mp p.old
  have hk := old c.colors
  obtain ⟨_,ht,m⟩ := p.context.products hk hk
  obtain ⟨F,hf,r⟩ := p.context.select ht (old c.parts) (old c.listing) p.generic hk _
    (fun L => L.indexTest)
  have eq (i) (hi : i ∈ K) (y) (hy : y ∈ K) : pairSet i y ∈ F ↔ ReadIndex D E g i y := by
    constructor
    · intro h
      obtain ⟨_,_,a,_,b,_,e',w⟩ := ((r _).mp h).2
      obtain ⟨ea,eb⟩ := groundPair_inj e'
      change ReadIndex D E g a b at w
      simpa only [ReadIndex,PSet.Mem.congr_left (pairSet_congr ea (.refl _)),
        PSet.Mem.congr_left (pairSet_congr (.refl _) eb)] using w
    · obtain ⟨_,hu,h₁,h₂⟩ := both i y
      exact fun t => (r _).mpr ⟨(m _).mpr ⟨_,hi,_,hy,.refl _⟩,_,hu,_,h₁,_,h₂,.refl _,t⟩
  refine ⟨_,hf,⟨fun _ h => (m _).mp ((r _).mp h).1,fun i hi => ⟨?_,?_⟩⟩,eq⟩
  · obtain ⟨_,hy,t⟩ := (p.context.read_total c hi).1
    exact ⟨_,hy,(eq _ hi _ hy).mpr t⟩
  · exact fun _ hy _ hz a b => (p.context.read_total c hi).2 _ hy _ hz
      ((eq _ hi _ hy).mp a) ((eq _ hi _ hz).mp b)

end IU1794.Extension.Internal.Ordinary.Total
end
