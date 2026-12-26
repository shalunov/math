import IU892PullRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N cp)
open IU821FO (OpenAt AllOpen)
universe u
variable {X : Type u} [L.Structure X] {w c d mu f a b e v : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w)
variable (ad : AD w) (hm : Probability mu c w)
local notation "B" => native Z hw
local notation "Tape" => IU823FO.Real B

include Z hw hc hm in
theorem GD.null_minus (ha : GD a c w) (he : GD e c w) (hn : NullBorel mu e c w)
    (h : ∀ k, Closed k c w → Sub k a → DisjointIn k e → NullBorel mu k c w) :
    NullBorel mu a c w := by
  obtain ⟨F,hF,o,r⟩ := he
  obtain ⟨p,hp⟩ := Z.power c
  have ab := ha.borel Z hw hc
  obtain ⟨G,hG,t⟩ := Z.makeMap w p (fun l => ∃ u, Get (l (par F)) (l fstV) u ∧
    DiffSet (l sndV) (l (par a)) u) (by
      apply D.ex; apply D.conj; apply D.Get; apply D.DiffSet) (by
    intro i hi
    obtain ⟨u,k⟩ := hF.2.1 _ hi
    obtain ⟨x,z⟩ := Z.diff a u
    refine ⟨x,⟨(hp _).mpr (fun y hy => ab.1 y ((z y).mp hy).1),u,k,z⟩,?_⟩
    rintro x' ⟨_,u',k',z'⟩
    obtain rfl := hF.2.2 _ _ _ k' k
    exact Z.ext fun y => (z' y).trans (z y).symm)
  change ∀ i x, Get G i x → ∃ u, Get F i u ∧ DiffSet x a u at t
  have zero (i x : X) (gx : Get G i x) : NullBorel mu x c w := by
    obtain ⟨u,g,dx⟩ := t _ _ gx
    obtain ⟨y,dy⟩ := Z.diff c u
    have cy : Closed y c w := ⟨fun m p => ((dy m).mp p).1,u,
      reverse_diff (o _ _ g).1 dy,o _ _ g⟩
    have xy : Cap x a y := fun m => (dx m).trans (and_congr_right fun l =>
      ((dy m).trans (and_iff_right (ab.1 m l))).symm)
    obtain ⟨K,hK,ok,rk⟩ := GD.cap Z hw hc ha (closed_GD Z hw hc cy) xy
    by_contra bad
    obtain ⟨k,ck,sub,nn⟩ := positive_closed_inside Z hw hc hm hK ok rk bad
    exact nn (h k ck (fun m l => ((dx m).mp (sub m l)).1)
      (fun m l me => ((dx m).mp (sub m l)).2 (((r m).mp me).2 i u (hF.domain g) g)))
  obtain ⟨l,hl⟩ := Z.collect hG.1
  obtain ⟨y,hy⟩ := Z.join e l
  refine null_sub Z hw hm ab (null_join Z hw hm hn (null_sequence Z hw hm hG.1 zero hl) hy) ?_
  intro x hx
  apply (hy x).mpr
  by_cases he : x ∈ₘ l
  · exact .inr he
  refine .inl ((r x).mpr ⟨ab.1 _ hx,fun i u hi g => ?_⟩)
  obtain ⟨m,z⟩ := hG.total hi
  obtain ⟨u',g',dm⟩ := t _ _ z
  obtain rfl := hF.2.2 _ _ _ g' g
  exact Classical.byContradiction fun s => he ((hl x).mpr ⟨i,m,hi,z,(dm x).mpr ⟨hx,s⟩⟩)

include hc ad hm in
theorem bit_pull_null (hd : GD d c w) (hf : MapTo f d c) (h : ContinuousOn f d c w)
    (C : Tape) (ra : Region c (BitSet Z hw C) a) (p : Pre f a b)
    (he : GD e c w) (hn : NullBorel mu e c w)
    (z : ∀ k, Closed k c w → Sub k b → DisjointIn k e → NullBorel mu k c w) :
    NullBorel mu b c w := by
  obtain ⟨F,hF,r⟩ := row_graph Z hw (P:=BitRow Z hw C) (row_family Z hw C) c
  have un : SeqUnion a F w := by
    intro x
    rw [ra x]
    constructor
    · rintro ⟨hx,i,g⟩
      obtain ⟨u,t⟩ := hF.2.1 _ i.ok
      exact ⟨_,u,i.ok,t,(r i _ t _).mpr ⟨hx,g⟩⟩
    · rintro ⟨i,u,hi,t,xu⟩
      obtain ⟨hx,g⟩ := (r ⟨i,hi⟩ _ t x).mp xu
      exact ⟨hx,⟨i,hi⟩,g⟩
  obtain ⟨G,hG,ug,t⟩ := pull_sequence Z hf hF un p
  refine null_sequence Z hw hm hG ?_ ug
  intro i x gx
  obtain ⟨u,g,pr⟩ := t i x gx
  let j : N B := ⟨i,hF.domain g⟩
  have row := pull_countable_open Z hw hc (P:=fun k x =>
    OpenAt C (cp 0 (cp j k)) (bits Z hw x)) ad hd hf h
    (bit_family Z hw C j) (fun _ _ l => open_row Z hw hc C _ l) (r j _ g) pr
  refine GD.null_minus Z hw hc hm row he hn (fun k ck sub => z k ck ?_)
  exact fun m l => (ug m).mpr ⟨i,x,hG.domain gx,gx,sub m l⟩

#print axioms GD.null_minus
#print axioms bit_pull_null
end IU892Transfer
