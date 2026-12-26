import IU892MCategory
import IU892DLowerUnionStages
import IU892DMeasureHull

/-! A closed subset of A disjoint from a maximal lower envelope
cannot carry positive measure. This uses the actual increasing finite
unions and continuity from below inside the membership model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w mu c A a b f l u : M}

theorem matching_of_positiveAt (Z : ZF M) (hm : Probability mu c w)
    (ha : BorelSet a c w) (hb : BorelSet b c w)
    (h : ∀ i j, PositiveAt mu a i j ↔ PositiveAt mu b i j) :
    ∃ r, Get mu a r ∧ Get mu b r := by
  obtain ⟨s,hs,hmap,hcut,_⟩ := hm
  obtain ⟨r,hr⟩ := hmap.2.1 _ ((hs _).mpr ha)
  obtain ⟨t,ht⟩ := hmap.2.1 _ ((hs _).mpr hb)
  have part {v x e y : M} (hx : Get mu v x) (hy : Get mu e y)
      (hk : ∀ i j, PositiveAt mu v i j → PositiveAt mu e i j) : Sub x y := by
    intro p hp
    obtain ⟨i,j,_,_,hop⟩ := (hcut _ _ hx).1 p hp
    obtain ⟨y',hy',h⟩ := hk i j ⟨x,hx,p,hop,hp⟩
    have eq := hmap.2.2 _ _ _ hy' hy
    subst y'
    exact (hop.read Z y).mp h
  have eq : t = r := Z.ext fun p => ⟨part ht hr (fun i j => (h i j).mpr) p,
    part hr ht (fun i j => (h i j).mp) p⟩
  exact ⟨r,hr,eq ▸ ht⟩

theorem increment_matching (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hf : Graph f w) (hu : SeqUnion l f w)
    (h : ∀ k b, Get f k b → Closed b c w ∧ Sub b A)
    (hmax : ∀ b i d, Closed b c w → Sub b A → PositiveAt mu b i d → PositiveAt mu l i d)
    (hb : Closed b c w) (hba : Sub b A) (hj : JoinSet u l b) :
    ∃ r, Get mu l r ∧ Get mu u r := by
  obtain ⟨g,hg,hinc,hun,hstage⟩ := closed_stages Z hw hc hf hu h hb hba hj
  have hl := BorelSet.seq hu hf (fun _ _ he => closed_borel Z hw hc (h _ _ he).1)
  have hbu := BorelSet.join hj hl (closed_borel Z hw hc hb)
  apply matching_of_positiveAt Z hm hl hbu
  intro i d
  refine ⟨hm.mono Z hw hl hbu (fun x hx => (hj x).mpr (.inl hx)),?_⟩
  intro hp
  obtain ⟨s,hs,_,hcut,_,_,_,hcont⟩ := hm
  have hmap : MapTo g w s :=
    ⟨hg,fun n t ht => (hs t).mpr (closed_borel Z hw hc (hstage n t ht).2.1)⟩
  obtain ⟨r,hr,hid⟩ := hp
  have hcode := ((hcut _ _ hr).record hid).1
  obtain ⟨n,t,ht,hpos⟩ := (hcont g u i d hmap hinc hun hcode).mp ⟨r,hr,hid⟩
  obtain ⟨_,hct,hta⟩ := hstage n t ht
  exact hmax t i d hct hta hpos

theorem increment_null (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (hf : Graph f w) (hu : SeqUnion l f w)
    (h : ∀ k b, Get f k b → Closed b c w ∧ Sub b A)
    (hmax : ∀ b i d, Closed b c w → Sub b A → PositiveAt mu b i d → PositiveAt mu l i d)
    (hb : Closed b c w) (hba : Sub b A) (hd : DisjointIn l b) : NullBorel mu b c w := by
  obtain ⟨u,hj⟩ := Z.join l b
  obtain ⟨r,hr,hr'⟩ := increment_matching Z hw hc hm hf hu h hmax hb hba hj
  have hl := BorelSet.seq hu hf (fun _ _ he => closed_borel Z hw hc (h _ _ he).1)
  have hbu := BorelSet.join hj hl (closed_borel Z hw hc hb)
  refine null_gap_of_matching Z hw hm hl hbu (fun x hx => (hj x).mpr (.inl hx)) hr hr' ?_
  intro x
  rw [hj x]
  constructor
  · exact fun hx => ⟨.inr hx,fun hxl => hd x hxl hx⟩
  · exact fun hx => hx.1.resolve_left hx.2

#check matching_of_positiveAt
#check increment_matching
#check increment_null
#print axioms matching_of_positiveAt
#print axioms increment_matching
#print axioms increment_null
end DMeasure
end IU.SmallTests
