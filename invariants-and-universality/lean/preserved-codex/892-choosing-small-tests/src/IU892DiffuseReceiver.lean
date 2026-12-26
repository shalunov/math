import IU892PullClosed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N)
universe u
variable {X : Type u} [L.Structure X] {w c d mu f a b e v k : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w)
variable (ad : AD w) (hm : Probability mu c w)
local notation "B" => native Z hw

/-- A continuous injection of a positive G-delta part into coin tapes.
Only upper dyadic bounds on internally finite cylinder unions are required. -/
def CoinPart (mu k c : X) := ∃ d f, GD d c w ∧ Sub d k ∧ ¬ NullBorel mu d c w ∧
  MapTo f d c ∧ InjectiveOn f ∧ ContinuousOn f d c w ∧ MarginalBound Z hw mu f c

include hc ad hm in
theorem null_side (hd : GD d c w) (hf : MapTo f d c) (hi : InjectiveOn f)
    (h : ContinuousOn f d c w) (q : MarginalBound Z hw mu f c)
    (a : X) (side : ∀ t, Closed t c w → Sub t d → Sub t a → NullBorel mu t c w) :
    ∃ l, NullBorel mu l c w ∧ ∀ x, x ∈ₘ d → x ∈ₘ a → x ∈ₘ l := by
  obtain ⟨s,hs⟩ := Z.cut c (fun v => ∃ x, x ∈ₘ v (param a) ∧ Get (v (param f)) x (v arg))
    (by apply D.ex; apply D.conj; apply D.atom; apply D.Get)
  change ∀ y, y ∈ₘ s ↔ y ∈ₘ c ∧ ∃ x, x ∈ₘ a ∧ Get f x y at hs
  have rel {x y : X} (g : Get f x y) : y ∈ₘ s ↔ x ∈ₘ a := by
    refine (hs y).trans ⟨?_,fun t => ⟨hf.range g,x,t,g⟩⟩
    rintro ⟨_,z,za,r⟩
    exact hi z x y r g ▸ za
  obtain ⟨_,_,_,C,E,b,e,_,_,_,_,_,small,_,rb,_,re,he,matchA⟩ :=
    original_indicator Z hw ad hc (a:=s) (fun x hx => ((hs x).mp hx).1)
  obtain ⟨u,pu⟩ := pre_exists Z hf.1 b
  obtain ⟨v,pv⟩ := pre_exists Z hf.1 e
  have nv := pull_small Z hw hc hm hd hf h q small re he pv
  have gv := pull_countable_open Z hw hc
    (P:=fun i x => IU821FO.OpenAt E i (bits Z hw x)) ad hd hf h
    (open_family Z hw E) (fun i _ r => open_row Z hw hc E i r) re pv
  have read {x : X} (xd : x ∈ₘ d) (xv : ¬ x ∈ₘ v) : x ∈ₘ a ↔ x ∈ₘ u := by
    obtain ⟨y,r⟩ := hf.total xd
    exact (rel r).symm.trans ((matchA y (fun ye => xv ((pv.eval hf r).mpr ye))).trans
      (pu.eval hf r).symm)
  have nu := bit_pull_null Z hw hc ad hm hd hf h C rb pu gv nv (fun t ct sub dis =>
    side t ct (BM.sub_trans sub (pu.sub hf.1))
      (fun x xt => (read (pu.sub hf.1 _ (sub _ xt)) (dis x xt)).mpr (sub _ xt)))
  obtain ⟨l,hl⟩ := Z.join u v
  refine ⟨l,null_join Z hw hm nu nv hl,fun x xd xa => (hl x).mpr ?_⟩
  by_cases xv : x ∈ₘ v
  · exact .inr xv
  · exact .inl ((read xd xv).mp xa)

include hc ad hm in
theorem closed_piece (h : CoinPart Z hw mu k c) (a : X) :
    ∃ t, Closed t c w ∧ Sub t k ∧ (Sub t a ∨ DisjointIn t a) ∧ ¬ NullBorel mu t c w := by
  obtain ⟨d,f,hd,dk,pos,hf,hi,g,q⟩ := h
  by_contra bad
  obtain ⟨r,nr,jr⟩ := null_side Z hw hc ad hm hd hf hi g q a (fun t ct td ta =>
    Classical.byContradiction fun p => bad ⟨t,ct,BM.sub_trans td dk,.inl ta,p⟩)
  obtain ⟨b,db⟩ := Z.diff d a
  obtain ⟨s,ns,js⟩ := null_side Z hw hc ad hm hd hf hi g q b (fun t ct td tb =>
    Classical.byContradiction fun p => bad ⟨t,ct,BM.sub_trans td dk,
      .inr (fun x xt => ((db x).mp (tb _ xt)).2),p⟩)
  obtain ⟨l,hl⟩ := Z.join r s
  refine pos (null_sub Z hw hm (hd.borel Z hw hc) (null_join Z hw hm nr ns hl)
    fun x xd => (hl x).mpr ?_)
  by_cases xa : x ∈ₘ a
  · exact .inl (jr x xd xa)
  · exact .inr (js x xd ((db x).mpr ⟨xd,xa⟩))

/- A failure in the original model excludes even such a map on any
positive G-delta part of the actual diffuse closed carrier. -/
include hc ad hm in
theorem failure_no_coin_part (ha : Sub a c) (bad : ¬ Completed mu a c w) :
    ∃ k, Closed k c w ∧ ¬ NullBorel mu k c w ∧ NoPointMass mu k c w ∧ Fine mu k w ∧
      ¬ CoinPart Z hw mu k c := by
  obtain ⟨k,cl,p,atom,fine,mono⟩ := failure_diffuse Z hw ad hc hm ha bad
  refine ⟨k,cl,p,atom,fine,fun h => ?_⟩
  obtain ⟨t,ct,tk,side,nt⟩ := closed_piece Z hw hc ad hm h a
  exact nt (mono t ct tk side)

#check closed_piece
#check failure_no_coin_part
#print axioms closed_piece
#print axioms failure_no_coin_part
end IU892Transfer
