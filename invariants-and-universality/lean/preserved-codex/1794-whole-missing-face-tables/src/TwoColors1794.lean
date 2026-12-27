import KappaInitial1794

/-! Encode a condition by the two-color partition separating its principal
cone from its incompatible complement. -/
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

def Distinguish (C R p a b q y : Obj.{u}) :=
  (pairSet q p ∈ R ∧ y.Equiv a) ∨
    ((¬ ∃ r ∈ C, pairSet r q ∈ R ∧ pairSet r p ∈ R) ∧ y.Equiv b)

namespace Context
variable (l : Context V C R g e k)
include l

theorem cone (hp : p ∈ C) (hq : q ∈ C)
    (h : ∀ r ∈ C, pairSet r q ∈ R → ∃ s ∈ C, pairSet s r ∈ R ∧ pairSet s p ∈ R) :
    pairSet q p ∈ R := by
  obtain ⟨i,ei⟩ := (l.o.carrier _).mp hp
  obtain ⟨j,ej⟩ := (l.o.carrier _).mp hq
  apply (PSet.Mem.congr_left (pairSet_congr ej ei)).mpr
  apply (l.o.order _ _).mpr
  apply l.ref
  apply below_iff.mpr
  intro u uj
  obtain ⟨s,hs,su,sp⟩ := h _ (l.o.inside u)
    ((PSet.Mem.congr_left (pairSet_congr (.refl _) ej)).mpr ((l.o.order _ _).mpr uj))
  obtain ⟨v,ev⟩ := (l.o.carrier _).mp hs
  exact ⟨v,(l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr ev (.refl _))).mp su),
    e.mono ((l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr ev ei)).mp sp))⟩

theorem two_colors (hk : K ∈ V) (ha : a ∈ K) (hb : b ∈ K) (ne : ¬a.Equiv b)
    (hp : p ∈ C) : ∃ W ∈ V, Partition C R K W ∧
      ∀ q ∈ C, pairSet q p ∈ R ↔ pairSet q a ∈ W := by
  have hc := l.c
  have hr := l.r
  have av := l.d.trans hk ha
  have bv := l.d.trans hk hb
  have pv := l.d.trans hc hp
  have fm : Binary V (Distinguish C R p a b) := by unfold Binary Distinguish; ground_formula
  have ex : Compatible (Distinguish C R p a b) := by
    rintro q y r z eq ey (⟨h,u⟩|⟨h,u⟩)
    · exact .inl ⟨(PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mp h,ey.symm.trans u⟩
    exact .inr ⟨fun ⟨_,hs,sr,sp⟩ => h ⟨_,hs,
      (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mpr sr,sp⟩,ey.symm.trans u⟩
  obtain ⟨F,hf,_,m⟩ := l.d.relation hc hk _ fm ex
  have dec : Deciding C R K F := by
    refine ⟨?_,?_,?_⟩
    · intro q hq y hy z hz u v
      rcases (m _ hq _ hy).mp u with h|h <;> rcases (m _ hq _ hz).mp v with j|j
      · exact h.2.trans j.2.symm
      · exact (j.1 ⟨_,hq,l.refl hq,h.1⟩).elim
      · exact (h.1 ⟨_,hq,l.refl hq,j.1⟩).elim
      · exact h.2.trans j.2.symm
    · intro q hq y hy e' r hr' le
      apply (m _ hr' _ hy).mpr
      rcases (m _ hq _ hy).mp e' with h|h
      · exact .inl ⟨l.trans hr' hq hp le h.1,h.2⟩
      exact .inr ⟨fun ⟨_,hs,sr,sp⟩ => h.1 ⟨_,hs,l.trans hs hr' hq sr le,sp⟩,h.2⟩
    · intro q hq
      by_cases he : ∃ r ∈ C, pairSet r q ∈ R ∧ pairSet r p ∈ R
      · obtain ⟨_,hs,sq,sp⟩ := he
        exact ⟨_,hs,sq,_,ha,(m _ hs _ ha).mpr (.inl ⟨sp,.refl _⟩)⟩
      exact ⟨_,hq,l.refl hq,_,hb,(m _ hq _ hb).mpr (.inr ⟨he,.refl _⟩)⟩
  obtain ⟨W,hw,w,h,sub⟩ := l.regularize hk hf dec
  refine ⟨_,hw,w,fun q hq => ⟨fun le => sub _ hq _ ha
    ((m _ hq _ ha).mpr (.inl ⟨le,.refl _⟩)),fun e' => l.cone hp hq ?_⟩⟩
  intro r hr' le
  obtain ⟨_,hs,sr,sa⟩ := (h q hq _ ha).mp e' _ hr' le
  exact ⟨_,hs,sr,((m _ hs _ ha).mp sa).elim And.left (fun v => (ne v.2).elim)⟩

theorem order_size (c : Catalogue V C R K D E) (ha : a ∈ K) (hb : b ∈ K)
    (ne : ¬a.Equiv b) : SetAtMost V C K := by
  have hd := c.parts
  have he := c.listing
  have hc := l.c
  have hr := l.r
  have av := l.d.trans c.colors ha
  let m (i p : Obj.{u}) := ∃ W ∈ D, pairSet i W ∈ E ∧
    ∀ q ∈ C, pairSet q p ∈ R ↔ pairSet q a ∈ W
  apply l.d.map_bound c.colors hc m
  · unfold Binary m
    simp only [iff_iff_implies_and_implies]
    ground_formula
  · intro i p j q ei ep t
    simpa only [m,PSet.Mem.congr_left (pairSet_congr ei (.refl _)),
      PSet.Mem.congr_left (pairSet_congr (.refl _) ep)] using t
  · rintro i hi p hp q hq ⟨W,hw,iw,s⟩ ⟨Z,hz,iz,t⟩
    have eq := (c.func.2 _ hi).2 _ hw _ hz iw iz
    obtain ⟨u,eu⟩ := (l.o.carrier _).mp hp
    obtain ⟨v,ev⟩ := (l.o.carrier _).mp hq
    have same (r) (hr' : r ∈ C) := (s _ hr').trans
      ((PSet.Mem.congr_right eq).trans (t _ hr').symm)
    have uv := (l.o.order u v).mp ((PSet.Mem.congr_left (pairSet_congr eu ev)).mp
      ((same _ hp).mp (l.refl hp)))
    have vu := (l.o.order v u).mp ((PSet.Mem.congr_left (pairSet_congr ev eu)).mp
      ((same _ hq).mpr (l.refl hq)))
    exact eu.trans ((le_antisymm uv vu).symm ▸ ev.symm)
  · intro p hp
    obtain ⟨_,hw,w,u⟩ := l.two_colors c.colors ha hb ne hp
    have wd := (c.exact _ hw).mpr w
    obtain ⟨_,hi,v⟩ := c.onto _ wd
    exact ⟨_,hi,_,wd,v,u⟩

end Context

end IU1794.Extension.Internal.Ordinary.Total
end
