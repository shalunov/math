import IU892DiffuseReceiver
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d mu f a b e v k x y z : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w)

def Before (w x y : X) := ∃ i p q, i ∈ₘ w ∧ AgreeBefore x y i ∧ Get x i p ∧ Get y i q ∧ p ∈ₘ q

theorem beforeD {α : Type*} (w x y : α) :
    D fun v : α → X => Before (v w) (v x) (v y) := by
  unfold Before
  apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.atom
  apply D.conj; apply D.AgreeBefore; apply D.conj; apply D.Get; apply D.conj; apply D.Get; apply D.atom

include Z hw hc in
theorem script (hx : x ∈ₘ c) : MapTo x w w := by
  obtain ⟨b,hb,g⟩ := hc
  exact binary_map Z hw hb ((g x).mp hx)

include Z hw hc in
theorem Before.irrefl (hx : x ∈ₘ c) : ¬ Before w x x := by
  rintro ⟨i,p,q,_,_,u,v,l⟩
  exact Z.irrefl _ ((script Z hw hc hx).single u v ▸ l : q ∈ₘ q)

include Z hw hc in
theorem before_cases (hx : x ∈ₘ c) (hy : y ∈ₘ c) :
    Before w x y ∨ x = y ∨ Before w y x := by
  have f := script Z hw hc hx
  have g := script Z hw hc hy
  by_cases e : x = y
  · exact .inr (.inl e)
  obtain ⟨a,ha⟩ := Z.cut w (fun l => ¬ SameAt (l (param x)) (l (param y)) (l arg))
    (by apply D.neg; apply D.SameAt)
  change ∀ i, i ∈ₘ a ↔ i ∈ₘ w ∧ ¬ SameAt x y i at ha
  have ne : ∃ i, i ∈ₘ a := by
    by_contra t
    exact e (Z.mapExt f.1 g.1 (fun i hi => Classical.byContradiction fun l => t ⟨i,
      (ha i).mpr ⟨hi,l⟩⟩))
  obtain ⟨i,ia,m⟩ := Z.foundation a ne
  obtain ⟨hi,n⟩ := (ha _).mp ia
  have ag : AgreeBefore x y i := fun j hj => Classical.byContradiction fun l =>
    m j hj ((ha _).mpr ⟨hw.closed Z hi _ hj,l⟩)
  obtain ⟨p,u⟩ := f.total hi
  obtain ⟨q,v⟩ := g.total hi
  rcases hw.trichotomy Z (f.range u) (g.range v) with l|rfl|l
  · exact .inl ⟨_,_,_,hi,ag,u,v,l⟩
  · exact (n (fun _ _ r t => (f.single r u).trans (g.single v t))).elim
  · exact .inr (.inr ⟨_,_,_,hi,BM.ag_symm ag,v,u,l⟩)

include Z hw hc in
theorem Before.trans (hx : x ∈ₘ c) (hy : y ∈ₘ c) (hz : z ∈ₘ c)
    (h : Before w x y) (l : Before w y z) : Before w x z := by
  obtain ⟨i,p,q,hi,ag,u,v,pq⟩ := h
  obtain ⟨j,r,s,hj,bg,e,t,rs⟩ := l
  have g := script Z hw hc hy
  rcases hw.trichotomy Z hi hj with ij|rfl|ji
  · obtain ⟨a,k⟩ := (script Z hw hc hz).total hi
    obtain rfl := bg i ij _ _ v k
    exact ⟨_,_,_,hi,BM.ag_trans Z hw g hi ag
      (BM.ag_le bg (hw.transitive Z hj i ij)),u,k,pq⟩
  · obtain rfl := g.single e v
    exact ⟨_,_,_,hi,BM.ag_trans Z hw g hi ag bg,u,t,
      hw.transitive Z ((script Z hw hc hz).range t) _ rs _ pq⟩
  · obtain ⟨a,k⟩ := (script Z hw hc hx).total hj
    obtain rfl := ag j ji _ _ k e
    exact ⟨_,_,_,hj,BM.ag_trans Z hw g hj (BM.ag_le ag (hw.transitive Z hi j ji)) bg,k,t,rs⟩

include Z hw hc in
theorem Before.neighborhoods (hx : x ∈ₘ c) (hy : y ∈ₘ c) (h : Before w x y) :
    ∃ s t, Word s w ∧ Word t w ∧ Sub s x ∧ Sub t y ∧
      ∀ u v, u ∈ₘ c → v ∈ₘ c → Sub s u → Sub t v → Before w u v := by
  have fx := script Z hw hc hx
  have fy := script Z hw hc hy
  obtain ⟨i,p,q,hi,ag,u,v,pq⟩ := h
  obtain ⟨j,hj⟩ := Z.succ i
  have jw := hw.1.2 _ _ hi hj
  obtain ⟨b,hb,g⟩ := id hc
  obtain ⟨s,hs,sx⟩ := BM.restrict_script Z ((g _).mp hx) (hw.closed Z jw)
  obtain ⟨t,ht,ty⟩ := BM.restrict_script Z ((g _).mp hy) (hw.closed Z jw)
  refine ⟨s,t,⟨_,_,hb,jw,hs⟩,⟨_,_,hb,jw,ht⟩,sx,ty,fun a d ac dc sa td => ?_⟩
  have ax := BM.prefix_ag hs.1 (script Z hw hc ac) fx sa sx
  have yd := BM.prefix_ag ht.1 fy (script Z hw hc dc) ty td
  obtain ⟨m,k⟩ := (script Z hw hc ac).total hi
  obtain ⟨n,l⟩ := (script Z hw hc dc).total hi
  obtain rfl := ax i (BM.succ_hit hj) _ _ k u
  obtain rfl := yd i (BM.succ_hit hj) _ _ v l
  have sub : Sub i j := fun x h => (hj x).mpr (.inl h)
  exact ⟨_,_,_,hi,BM.ag_trans Z hw fy hi
    (BM.ag_trans Z hw fx hi (BM.ag_le ax sub) ag) (BM.ag_le yd sub),k,l,pq⟩
#print axioms before_cases
#print axioms Before.trans
#print axioms Before.neighborhoods
end IU892Transfer
