import IU892DistributionGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S)
open IU821FO (pow pow_pos Cyl)
universe u
variable {X : Type u} [L.Structure X] {w mu c k d f x y a b l : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

include hm in
theorem exact_cylinder (H : Distribution Z hw mu c k d f) (g : Get f x y) (n : N B) :
    ∃ i : N B, ∃ a b, LowerCut a mu k w i.v (pow n).v ∧
      LowerCut b mu k w (S i).v (pow n).v ∧ x ∈ₘ b ∧ ¬ x ∈ₘ a ∧
      ∀ z v, Get f z v → (Cyl (bits Z hw v) n = Cyl (bits Z hw y) n ↔ z ∈ₘ b ∧ ¬ z ∈ₘ a) := by
  obtain ⟨r,acc,u,nz,t⟩ := H.readout x y g
  let i := rank r n
  let j := pow n
  obtain ⟨a,ha⟩ := lower_exists Z mu k w i.v j.v
  obtain ⟨b,hb⟩ := lower_exists Z mu k w (S i).v j.v
  have xk := H.domain _ (H.graph.1.domain g)
  have h := rank_bin Z hw u nz n
  refine ⟨i,a,b,ha,hb,(lower_read Z hm xk acc hb).mpr h.2,
    fun xa => (lower_read Z hm xk acc ha).mp xa h.1,?_⟩
  intro z v e
  obtain ⟨s,ac,wc,ns,m⟩ := H.readout z v e
  have zk := H.domain _ (H.graph.1.domain e)
  have read : Bin Z hw s i j ↔ z ∈ₘ b ∧ ¬ z ∈ₘ a := by
    rw [lower_read Z hm zk ac hb,lower_read Z hm zk ac ha,not_not]
    exact and_comm
  rw [m,t,← read]
  have rnk := rank_bin Z hw wc ns n
  constructor
  · intro eq
    have e' : rank s n = i := rank_agree (M:=B) (r:=s) (s:=r) (i:=n)
      (IU821FO.agreeCyl (by rw [eq]; exact IU821FO.own _ _))
    exact e' ▸ rnk
  intro bs
  exact IU821FO.cyl_eq (agree_rank (M:=B) (r:=s) (s:=r) (i:=n)
    (Bin.unique Z hw wc (pow_pos _) rnk bs))

include hc hm in
theorem digit_local (ck : Closed k c w) (H : Distribution Z hw mu c k d f)
    (g : Get f x y) (n : N B) :
    ∃ t, Word t w ∧ Sub t x ∧ ∀ z v, Get f z v → Sub t z →
      Cyl (bits Z hw v) n = Cyl (bits Z hw y) n := by
  obtain ⟨i,a,b,ha,hb,xb,xa,ev⟩ := exact_cylinder Z hw hm H g n
  have xd := H.graph.1.domain g
  have xc := ck.1 _ (H.domain _ xd)
  obtain ⟨_,o,ho,op⟩ := ha.closed Z hw hc hm ck
  obtain ⟨s,ws,sx,h⟩ := op.2 x ((ho x).mpr ⟨xc,xa⟩)
  obtain ⟨t,wt,tx,q⟩ := edge_local Z hw hc hm ck H.free (S i).ok (pow n).ok hb xd xb
  obtain ⟨l,wl,lx,sl,tl⟩ := common_at Z hw hc xc ws wt sx tx
  refine ⟨l,wl,lx,fun z v e lz => (ev z v e).mpr ?_⟩
  have zk := H.domain _ (H.graph.1.domain e)
  exact ⟨q z zk (BM.sub_trans tl lz),((ho z).mp (h _ (ck.1 z zk) (BM.sub_trans sl lz))).2⟩

include hc hm in
theorem digit_bound (ck : Closed k c w) (atom : NoPointMass mu k c w) (fine : Fine mu k w)
    (H : Distribution Z hw mu c k d f) (n u : N B) (hl : BorelSet l c w)
    (h : ∀ x, x ∈ₘ l → ∃ y, Get f x y ∧ Cyl (bits Z hw y) n = u) :
    ¬ PositiveAt mu l (1 : N B).v (pow n).v := by
  by_cases ne : ∃ x, x ∈ₘ l
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨y,g,rfl⟩ := h _ hx
    obtain ⟨i,a,b,ha,hb,_,_,ev⟩ := exact_cylinder Z hw hm H g n
    obtain ⟨p,dp⟩ := Z.diff b a
    have hp := (closed_borel Z hw hc (hb.closed Z hw hc hm ck)).relative_diff Z
      (closed_borel Z hw hc (ha.closed Z hw hc hm ck)) dp
    intro pos
    apply interval_estimate Z hw hc hm ck atom fine i _ (pow_pos n) ha hb dp
    apply hm.mono Z hw hl hp _ pos
    intro z hz
    obtain ⟨v,t,e⟩ := h _ hz
    exact (dp z).mpr ((ev _ _ t).mp e)
  exact null_avoid hm (empty_closed_null Z hw hc hm (z:=l) (fun x hx => ne ⟨x,hx⟩)).2

#print axioms exact_cylinder
#print axioms digit_local
#print axioms digit_bound
end IU892Transfer
