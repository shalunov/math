import IU892BorelStages
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w mu c F R E d u t : X}
variable (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w) (hm : Probability mu c w)
include Z hw ad hc hm

theorem simultaneous_inner (hF : Graph F w) (sub : ∀ i a, Get F i a → Sub a c) :
    ∃ R E, Graph R w ∧ NullBorel mu E c w ∧ ∀ i a b, Get F i a → Get R i b →
      BorelSet b c w ∧ Sub b a ∧ ∀ x, x ∈ₘ a → ¬ x ∈ₘ E → x ∈ₘ b := by
  obtain ⟨R,hR,r⟩ := borel_inner_rows Z hw ad hc hm hF sub
  obtain ⟨H,hH,h⟩ := row_differences Z hF hR
  obtain ⟨G,E,hG,he,n,cover⟩ := simultaneous_hulls Z hw ad hc hm hH (by
    intro i t e
    obtain ⟨a,l,g,k,q⟩ := h i t e
    exact (r _ _ _ g k).2.2 _ q)
  refine ⟨R,E,hR,n,fun i a b ga gb =>
    ⟨(r _ _ _ ga gb).1,(r _ _ _ ga gb).2.1,fun x xa xe => ?_⟩⟩
  obtain ⟨t,f⟩ := hH.2.1 i (hF.domain ga)
  obtain ⟨a',b',k,l,q⟩ := h i t f
  obtain rfl := hF.2.2 _ _ _ k ga
  obtain rfl := hR.2.2 _ _ _ l gb
  obtain ⟨v,g⟩ := hG.2.1 i (hH.domain f)
  by_contra bad
  exact xe ((he x).mpr ⟨i,v,hH.domain f,g,(cover _ _ _ f g).2 _ ((q _).mpr ⟨xa,bad⟩)⟩)

theorem monotone_tail (hF : Graph F w) (inc : Increasing F)
    (sub : ∀ i a, Get F i a → Sub a c) (small : OuterNull mu t c w)
    (eventual : ∀ x, x ∈ₘ c → ¬ x ∈ₘ t → ∃ i a, Get F i a ∧ x ∈ₘ a) (dw : d ∈ₘ w) :
    ∃ n b, n ∈ₘ w ∧ BorelSet b c w ∧ Budget mu b d ∧
      ∀ x, x ∈ₘ c → ¬ x ∈ₘ b → ∀ i a, (i = n ∨ n ∈ₘ i) → Get F i a → x ∈ₘ a := by
  obtain ⟨R,E,hR,ne,r⟩ := simultaneous_inner Z hw ad hc hm hF sub
  obtain ⟨v,nv,tv⟩ := (completed_outerNull_iff_hull Z hw hm).mp
    ⟨arbitrary_completed Z hw ad hc hm small.1,small⟩
  obtain ⟨z,hz⟩ := Z.empty
  have br (i a : X) (g : Get R i a) : BorelSet a c w := by
    obtain ⟨b,e⟩ := hF.2.1 _ (hR.domain g)
    exact (r i b a e g).1
  obtain ⟨G,hG,gm,stage⟩ := borel_stages Z hw hR br hz (empty_closed_null Z hw hc hm hz).2.1
  obtain ⟨u,hu⟩ := Z.collect hG
  have bu := BorelSet.seq hu hG (fun _ _ h => (stage _ _ h).2)
  obtain ⟨l,dl⟩ := Z.diff c u
  have nl : NullBorel mu l c w := by
    obtain ⟨s,j⟩ := Z.join v E
    apply null_sub Z hw hm (bu.diff dl) (null_join Z hw hm nv ne j)
    intro x xl
    obtain ⟨xc,xu⟩ := (dl _).mp xl
    by_contra xs
    have xt : ¬ x ∈ₘ t := fun a => xs ((j _).mpr (.inl (tv _ a)))
    have xe : ¬ x ∈ₘ E := fun a => xs ((j _).mpr (.inr a))
    obtain ⟨i,a,g,xa⟩ := eventual x xc xt
    obtain ⟨b,e⟩ := hR.2.1 i (hF.domain g)
    obtain ⟨p,sp⟩ := Z.succ i
    have pw := hw.1.2 i p (hF.domain g) sp
    obtain ⟨y,k⟩ := hG.2.1 p pw
    exact xu ((hu x).mpr ⟨p,y,pw,k,((stage _ _ k).1 x).mpr (.inr
      ⟨i,b,BM.succ_hit sp,e,(r _ _ _ g e).2.2 x xa xe⟩)⟩)
  obtain ⟨n,p,q,g,pu,eq,bq,bd⟩ := exhaustion_budget Z hw hm hG
    (fun _ _ e => (stage _ _ e).2) gm hu dw
  obtain ⟨b,db⟩ := Z.diff c p
  have bb := (stage _ _ g).2.diff db
  have gap : DiffSet l b q := by
    intro x
    rw [dl x,db x,eq x]
    exact ⟨fun h => ⟨⟨h.1,fun m => h.2 (pu _ m)⟩,fun m => h.2 m.1⟩,
      fun h => ⟨h.1.1,fun m => h.2 ⟨m,h.1.2⟩⟩⟩
  obtain ⟨y,m,o⟩ := matching_of_null_gap Z hw hm bq bb
    (fun x h => (db x).mpr ⟨bq.1 x h,((eq x).mp h).2⟩) gap nl
  refine ⟨n,b,hG.domain g,bb,?_,?_⟩
  · rintro a ha ⟨v',e,pos⟩
    obtain ⟨_,_,f,_⟩ := hm
    exact bd _ ha ⟨_,m,f.2.2 _ _ _ e o ▸ pos⟩
  intro x xc xb i a le e
  have xp : x ∈ₘ p := Classical.byContradiction fun h => xb ((db x).mpr ⟨xc,h⟩)
  obtain ⟨k,b',kn,s,q'⟩ := (((stage _ _ g).1 x).mp xp).resolve_left (hz x)
  obtain ⟨a',f⟩ := hF.2.1 k (hR.domain s)
  have ki : k ∈ₘ i := le.elim (fun h => h.symm ▸ kn)
    (fun h => hw.transitive Z (hF.domain e) _ h k kn)
  exact inc _ _ _ _ ki f e x ((r _ _ _ f s).2.1 x q')

#check monotone_tail
#print axioms monotone_tail
end IU892Transfer
