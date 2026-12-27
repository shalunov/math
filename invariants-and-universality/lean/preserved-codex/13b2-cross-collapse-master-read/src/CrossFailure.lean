import CrossPacket
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {π f d r R I X W : M.obj}

theorem absent [Countable M.obj] (name : EdgeName A N) (g : Generic (first M) G)
    {U Z : (Ext g).obj} (orig : Original g A π f d r D R U Z)
    (fixed : Settled A N d r D R I X W a) : ¬ Failure A a D := by
  rintro ⟨s,J,L,packet,fail⟩
  obtain ⟨q,v,sub⟩ := add_packet fixed.decision.1 packet
  obtain ⟨Y,k,hq⟩ := generate (first M) v.1
  have ha := k.weaker _ hq _ v
  have covers := (fixed.decision.in_extension name k ha).2.2.2
  obtain ⟨y,hy,j⟩ := covers ((emb k).j (M.ordered s J)) (((emb k).mem _ _).mpr ((stock_pair _ _ _).mpr packet.1))
  obtain ⟨b,hb,rfl⟩ := ((emb k).members _ _).mp hy
  obtain ⟨t,K,w,rfl⟩ := split_stock A (orig.sub _ hb)
  apply fail t K hb
  rcases (bound_test k packet.1 w).mp j with ⟨p,hp,c⟩ | ⟨p,hp,c⟩
  · obtain ⟨i,hi,row⟩ := (orig.range _).mp hb
    exact .inl (change_labels k hp hq v.2.2 (fun _ hx =>
      ⟨_,(fixed.forces_labels hi row hx).2.1⟩) c)
  · exact .inr (change_labels k hp hq sub (fun _ hx => ⟨_,(packet.2.1.2 _ hx).2⟩) c)

theorem packet_of_generic (g : Generic (first M) G) (ha : a ∈ G) (u : PairOK A s J) :
    ∃ L q, q ∈ G ∧ Packet A a s J L ∧ M.sub L q := by
  obtain ⟨h,w⟩ := (A.handsets _).mp u.2.1
  obtain ⟨q,hq,b⟩ := meet_inputs g h (finite_count w)
  obtain ⟨L,m,sub,_,_⟩ := restricted (fixes (g.valid _ hq) b)
  exact ⟨L,q,hq,⟨u,m,fun _ hx _ c => unique_value g hq (sub _ (m.2 _ hx).2) ha c⟩,sub⟩

theorem below_of_compare (sub : M.sub a q) (c : Compare M M.omega (C M) a s J t K) :
    Compare M M.omega (C M) q s J t K := by
  refine ⟨c.1,c.2.1,?_⟩
  intro x hx
  obtain ⟨y,u,v,w⟩ := c.2.2 _ hx
  exact ⟨y,u,sub _ v,w⟩

theorem coverage (g : Generic (first M) G) (ha : a ∈ G) (sub : M.sub D A.Q)
    (no : ¬ Failure A a D) (x : (Ext g).obj) (hx : (successor A g).valid x) :
    ∃ y, (Ext g).mem y ((emb g).j D) ∧ Bound (W := Ext g) (successor A g) x y := by
  obtain ⟨b,hb,rfl⟩ := ((emb g).members A.Q _).mp hx
  obtain ⟨s,J,u,rfl⟩ := split_stock A hb
  obtain ⟨L,q,hq,p,sm⟩ := packet_of_generic g ha u
  by_contra fail
  apply no
  refine ⟨s,J,L,p,?_⟩
  intro t K h c
  apply fail
  refine ⟨_,((emb g).mem _ _).mpr h,(bound_test g u ((stock_pair _ _ _).mp (sub _ h))).mpr ?_⟩
  exact c.imp (fun v => ⟨_,ha,v⟩) (fun v => ⟨_,hq,below_of_compare sm v⟩)

end IU13B2.Dyadic.Cross
