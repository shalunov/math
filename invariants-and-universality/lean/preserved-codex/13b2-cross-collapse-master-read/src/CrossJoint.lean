import CrossTriple
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {p b x y : M.obj} (g : Generic (first M) G) {Y : Set (Ext g).obj}

include g in
theorem on_hand (h : M.mem a A.Q) : ∃ p ∈ G, Triple A (M.ordered p a) := by
  obtain ⟨s,J,b,rfl⟩ := split_stock A h
  obtain ⟨u,v⟩ := (A.handsets _).mp b.2.1
  obtain ⟨p,hp,d⟩ := meet_inputs g u (finite_count v)
  exact ⟨p,hp,(triple_iff _ _ _ _).mpr ⟨g.valid _ hp,b,d⟩⟩

theorem lower_hand (h : Triple A (M.ordered p a))
    (v : IU11121.Forcing.Refines (first M) q p) : Triple A (M.ordered q a) := by
  obtain ⟨_,u,s,J,rfl,c⟩ := triple_simple.mp h
  refine triple_simple.mpr ⟨v.1,u,s,J,rfl,?_⟩
  intro x hx
  obtain ⟨y,k⟩ := c _ hx
  exact ⟨y,v.2.2 _ k⟩

theorem lower_edge (s : M.sub p q) (h : Edge M M.omega (C M) p a) :
    Edge M M.omega (C M) q a := by
  obtain ⟨t,J,u,K,v,W,h,q₁,q₂,k⟩ := h
  exact ⟨_,_,_,_,_,_,h,q₁,q₂,below_of_compare s k⟩

theorem joint_directed (k : Generic (successor A g) Y)
    (hx : x ∈ joint A g Y) (hy : y ∈ joint A g Y) :
    ∃ z ∈ joint A g Y, IU11121.Forcing.Refines (tripleOrder A) z x ∧
      IU11121.Forcing.Refines (tripleOrder A) z y := by
  obtain ⟨u,p,a,rfl,hp,ha⟩ := hx
  obtain ⟨v,q,b,rfl,hq,hb⟩ := hy
  obtain ⟨z,hz,f,t⟩ := k.directed _ ha _ hb
  obtain ⟨c,hc,rfl⟩ := ((emb g).members A.Q _).mp (k.valid _ hz)
  obtain ⟨i,hi,d⟩ := (compare_at A g hc (triple_simple.mp u).2.1).mp f.2.2
  obtain ⟨j,hj,e⟩ := (compare_at A g hc (triple_simple.mp v).2.1).mp t.2.2
  obtain ⟨l,hl,w⟩ := on_hand g hc
  obtain ⟨r,hr,rp,rq⟩ := g.directed _ hp _ hq
  obtain ⟨s,hs,si,sj⟩ := g.directed _ hi _ hj
  obtain ⟨t,ht,tr,ts⟩ := g.directed _ hr _ hs
  obtain ⟨m,hm,mt,ml⟩ := g.directed _ ht _ hl
  have ok := lower_hand w ml
  exact ⟨_,⟨ok,m,c,rfl,hm,hz⟩,⟨ok,u,(step_simple _ _ _ _ _).mpr
      ⟨((mt.trans tr).trans rp).2.2,lower_edge ((mt.trans ts).trans si).2.2 d⟩⟩,
    ok,v,(step_simple _ _ _ _ _).mpr
      ⟨((mt.trans tr).trans rq).2.2,lower_edge ((mt.trans ts).trans sj).2.2 e⟩⟩

end IU13B2.Dyadic.Cross
