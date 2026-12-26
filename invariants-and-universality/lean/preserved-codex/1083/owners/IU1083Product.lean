import IU1083Fusion

/-! The product forcing and genericity in the other valuation extension. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

def squareOrder : Z := pairSep (fun x y => ∃ a b s, ∃ t ∈ words,
  x = pair a b ∧ y = pair s t ∧ pair a s ∈ order ∧ pair b t ∈ order) square square

theorem sq_iff (a b s t : Word) :
    pair (pairTag a b) (pairTag s t) ∈ squareOrder ↔ s <+: a ∧ t <+: b := by
  rw [squareOrder,mem_pairSep]
  constructor
  · rintro ⟨_,_,_,_,e,x,y,z,w,_,rfl,rfl,h,k⟩
    obtain ⟨e₁,e₂⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e₁
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e₂
    exact ⟨order_iff.mp h,order_iff.mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨_,pair_mem_prod.mpr ⟨tag_mem a,tag_mem b⟩,_,pair_mem_prod.mpr
      ⟨tag_mem s,tag_mem t⟩,rfl,_,_,_,_,tag_mem t,rfl,rfl,order_iff.mpr h,order_iff.mpr k⟩

def sq (a b : Word) : ↥square :=
  ⟨_,pair_mem_prod.mpr ⟨tag_mem a,tag_mem b⟩⟩

theorem sq_onto (p : ↥square) : ∃ a b, p = sq a b := by
  obtain ⟨x,hx,y,hy,h⟩ := mem_prod.mp p.property
  obtain ⟨a,rfl⟩ := mem_range.mp hx
  obtain ⟨b,rfl⟩ := mem_range.mp hy
  exact ⟨a,b,Subtype.ext h⟩

def ProductP (B : Base M) (ho : squareOrder ∈ M) : InternalForcing M where
  down := B.P.down
  carrier := square
  orderCode := squareOrder
  carrier_mem := (B.model.checkFragment B.P).prod B.nodes_in B.nodes_in
  order_mem := ho
  order_sub := by
    intro z hz
    obtain ⟨_,hx,_,hy,rfl,_⟩ := mem_pairSep.mp hz
    exact pair_mem_prod.mpr ⟨hx,hy⟩
  refl := by
    intro p
    obtain ⟨s,t,rfl⟩ := sq_onto p
    exact (sq_iff ..).mpr ⟨List.prefix_refl _,List.prefix_refl _⟩
  trans := by
    intro p q r h k
    obtain ⟨_,_,rfl⟩ := sq_onto p
    obtain ⟨_,_,rfl⟩ := sq_onto q
    obtain ⟨_,_,rfl⟩ := sq_onto r
    obtain ⟨a,b⟩ := (sq_iff ..).mp h
    obtain ⟨s,t⟩ := (sq_iff ..).mp k
    exact (sq_iff ..).mpr ⟨s.trans a,t.trans b⟩

def productFilter (x y : Cantor) : Set (↥square) :=
  {p | ∃ a b, p = sq a b ∧ x ∈ wordCylinder a ∧ y ∈ wordCylinder b}

theorem Mutual.generic (h : Mutual M c d) (B : Base M) (ho : squareOrder ∈ M) :
    Generic (ProductP B ho) (productFilter c d) where
  nonempty := ⟨_,[],[],rfl,by simp⟩
  directed := by
    rintro p q ⟨a,b,rfl,ha,hb⟩ ⟨s,t,rfl,hs,ht⟩
    obtain ⟨u,hu,ha',hs'⟩ := merge ha hs
    obtain ⟨v,hv,hb',ht'⟩ := merge hb ht
    exact ⟨sq u v,⟨_,_,rfl,hu,hv⟩,(sq_iff ..).mpr ⟨ha',hb'⟩,(sq_iff ..).mpr ⟨hs',ht'⟩⟩
  upward := by
    rintro p q ⟨a,b,rfl,ha,hb⟩ hq
    obtain ⟨s,t,rfl⟩ := sq_onto q
    obtain ⟨hs,ht⟩ := (sq_iff ..).mp hq
    exact ⟨_,_,rfl,hs.wordCylinder_subset ha,ht.wordCylinder_subset hb⟩
  meets := by
    intro D hD hsub hd
    obtain ⟨s,t,hs,ht,hst⟩ := h D hD hsub (by
      intro a b
      obtain ⟨q,hq,e⟩ := hd (sq a b)
      obtain ⟨s,t,rfl⟩ := sq_onto q
      obtain ⟨u,v⟩ := (sq_iff ..).mp hq
      exact ⟨s,t,u,v,e⟩)
    exact ⟨sq s t,⟨s,t,rfl,hs,ht⟩,hst⟩

theorem Mutual.left (h : Mutual M c d) (B : Base M) : Cohen M c := by
  intro D hD hsub hd
  obtain ⟨a,_,ha,_,h'⟩ := h (prod D words) ((B.model.checkFragment B.P).prod hD B.nodes_in)
    (by
      intro x hx
      obtain ⟨s,hs,t,ht,rfl⟩ := mem_prod.mp hx
      exact pair_mem_prod.mpr ⟨hsub hs,ht⟩)
    (by
      intro s t
      obtain ⟨u,hu,h⟩ := hd s
      exact ⟨_,_,hu,List.prefix_refl _,pair_mem_prod.mpr ⟨h,tag_mem t⟩⟩)
  exact ⟨_,ha,(pair_mem_prod.mp h').1⟩

/-- An entry of T already witnessed, or impossible on the entire rectangle. -/
def test (T : Z) : Z := pairSep (fun a b =>
    (∃ q ∈ words, pair a q ∈ order ∧ pair b q ∈ T) ∨
    ¬ ∃ u ∈ words, ∃ v ∈ words, pair u a ∈ order ∧ pair v b ∈ order ∧
      ∃ q ∈ words, pair u q ∈ order ∧ pair v q ∈ T) words words

def good (T : Z) (a b : Word) := ∃ q : Word, q <+: a ∧ pairTag b q ∈ T

theorem test_iff (T : Z) (a b : Word) : pairTag a b ∈ test T ↔
    good T a b ∨ ¬∃ u v, a <+: u ∧ b <+: v ∧ good T u v := by
  have g (s t : Word) : (∃ q ∈ words, pair (tag s) q ∈ order ∧ pair (tag t) q ∈ T) ↔
      good T s t := by
    constructor
    · rintro ⟨q,hq,h,k⟩
      obtain ⟨r,rfl⟩ := mem_range.mp hq
      exact ⟨_,order_iff.mp h,k⟩
    · rintro ⟨q,h,k⟩
      exact ⟨_,tag_mem q,order_iff.mpr h,k⟩
  rw [test,mem_pairSep]
  constructor
  · rintro ⟨_,_,_,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    refine h.imp (g a b).mp (fun k he => k ?_)
    obtain ⟨u,v,r,s,t⟩ := he
    exact ⟨_,tag_mem u,_,tag_mem v,order_iff.mpr r,order_iff.mpr s,(g u v).mpr t⟩
  · intro h
    refine ⟨_,tag_mem a,_,tag_mem b,rfl,h.imp (g a b).mpr (fun k he => k ?_)⟩
    obtain ⟨u,hu,v,hv,r,s,t⟩ := he
    obtain ⟨x,rfl⟩ := mem_range.mp hu
    obtain ⟨y,rfl⟩ := mem_range.mp hv
    exact ⟨x,y,order_iff.mp r,order_iff.mp s,(g x y).mp t⟩

theorem test_dense (T : Z) : Refines (test T) := by
  intro s t
  by_cases h : ∃ u v, s <+: u ∧ t <+: v ∧ good T u v
  · obtain ⟨u,v,hs,ht,hg⟩ := h
    exact ⟨u,v,hs,ht,(test_iff ..).mpr (.inl hg)⟩
  · exact ⟨s,t,List.prefix_refl _,List.prefix_refl _,(test_iff ..).mpr (.inr h)⟩

theorem Mutual.over (h : Mutual M c d) (B : Base M) (ht : ∀ T ∈ M, test T ∈ M) :
    Cohen (B.ext c) d := by
  intro D hD _ hd
  obtain ⟨τ,hτ,_,rfl⟩ := (mem_extension B.P (branch c) D).mp hD
  have read (s : Word) := (ground_table B.P B.model hτ).2.2 _ ((h.left B).generic B) (node s)
  obtain ⟨a,b,ha,hb,hw⟩ := h _ (ht _ (ground_table B.P B.model hτ).1)
    (by
      intro z hz
      obtain ⟨_,hx,_,hy,rfl,_⟩ := mem_pairSep.mp hz
      exact pair_mem_prod.mpr ⟨hx,hy⟩) (test_dense _)
  rcases (test_iff ..).mp hw with ⟨q,hq,he⟩ | hn
  · exact ⟨b,hb,(read b).mpr ⟨node q,branch_iff.mpr (hq.wordCylinder_subset ha),he⟩⟩
  · obtain ⟨t,ht',he⟩ := hd b
    obtain ⟨q,⟨s,rfl,hs⟩,hq⟩ := (read t).mp he
    obtain ⟨u,_,hua,hus⟩ := merge ha hs
    exact (hn ⟨u,t,hua,ht',s,hus,hq⟩).elim

end IU1083
