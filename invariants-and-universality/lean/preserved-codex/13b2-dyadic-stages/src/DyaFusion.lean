import DyaUnion
/-! Internally choose one decision per digit, then close below the whole run. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {G : Set V.obj} {p q R i : V.obj}

def Verdict (V : ZFCModel.{0}) (L R i q : V.obj) :=
  (∃ r, V.atPair L q r ∧ V.atPair R i r) ∨
  ∀ r t, V.atPair L r q → V.atPair L r t → ¬V.atPair R i t

def Ready (V : ZFCModel.{0}) (L R o p : V.obj) :=
  ∀ i, V.mem i o → Verdict V L R i p

theorem decide_one (R i : V.obj) (hp : Valid V p) :
    ∃ q, Refines (first V) q p ∧ Verdict V (pres V).edges R i q := by
  by_cases h : ∃ q t, Refines (first V) q p ∧ V.atPair (pres V).edges q t ∧ V.atPair R i t
  · obtain ⟨q,t,e,u,v⟩ := h
    exact ⟨q,e,.inl ⟨t,u,v⟩⟩
  · exact ⟨p,self hp,.inr fun r t e u v => h ⟨r,t,((pres V).edge _ _).mp e,u,v⟩⟩

theorem down (h : Verdict V (pres V).edges R i p) (e : Refines (first V) q p) :
    Verdict V (pres V).edges R i q := by
  rcases h with ⟨r,k,t⟩|n
  · exact .inl ⟨r,((pres V).edge _ _).mpr (e.trans (((pres V).edge _ _).mp k)),t⟩
  · exact .inr fun r t k => n r t (((pres V).edge _ _).mpr ((((pres V).edge _ _).mp k).trans e))

def Step (V : ZFCModel.{0}) (L R x y : V.obj) :=
  ∃ n p m q, x = V.ordered n p ∧ y = V.ordered m q ∧ m = V.succ n ∧
    V.atPair L q p ∧ Verdict V L R n q

theorem choose_steps (V : ZFCModel.{0}) (R : V.obj) :
    ∃ K f, V.Product V.omega (pres V).carrier K ∧ V.Map f K K ∧
      ∀ x, V.mem x K → Step V (pres V).edges R x (V.app f x) := by
  obtain ⟨K,k⟩ := V.cartesian V.omega (pres V).carrier
  obtain ⟨S,hS⟩ := V.relate K K (push (pres V).edges (V.env R))
    (fun s => Step V (s 2) (s 3) (s 0) (s 1)) (by unfold Step Verdict; sets16410)
  change V.Rel K K S (Step V (pres V).edges R) at hS
  obtain ⟨f,hf,h⟩ := select hS (fun x hx => by
    obtain ⟨n,p,hn,hp,rfl⟩ := (k x).mp hx
    obtain ⟨q,e,t⟩ := decide_one R n (((pres V).valid _).mp hp)
    exact ⟨_,(k _).mpr ⟨_,_,V.laws.infinity.1.2 _ hn,((pres V).valid _).mpr e.1,rfl⟩,
      n,p,_,q,rfl,rfl,rfl,((pres V).edge _ _).mpr e,t⟩)
  exact ⟨K,f,k,hf,h⟩

theorem run_decisions (hp : Valid V p) (R : V.obj) :
    ∃ f, Desc V f ∧ V.app f V.empty = p ∧ ∀ i, V.mem i V.omega →
      Verdict V (pres V).edges R i (V.app f (V.succ i)) := by
  obtain ⟨K,u,k,m,h⟩ := choose_steps V R
  have init := (k _).mpr ⟨V.empty,p,V.laws.infinity.1.1,((pres V).valid _).mpr hp,rfl⟩
  obtain ⟨w,hw,run⟩ := V.iterate m init
  have step (n b) (_hn : V.mem n V.omega) (e : V.atPair w n (V.ordered n b)) :
      ∃ q, V.atPair w (V.succ n) (V.ordered (V.succ n) q) ∧ Refines (first V) q b ∧
        Verdict V (pres V).edges R n q := by
    have t := (pair_domain hw e).2
    obtain ⟨i,a,j,q,v,d,rfl,c,l⟩ := h _ t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
    have r := run.2 _ _ _ _ e (m.2 _ t).2 rfl
    rw [d] at r
    exact ⟨q,r,((pres V).edge _ _).mp c,l⟩
  have index : ∀ i, V.mem i V.omega → ∃ b, V.atPair w i (V.ordered i b) := by
    have a : ∀ i, V.mem i V.omega → ∃ b z, z = V.ordered i b ∧ V.atPair w i z := by
      refine V.induct (V.env w) (fun s => ∃ b z, z = V.ordered (s 0) b ∧ V.atPair (s 1) (s 0) z)
        (by int16410) ⟨p,_,rfl,run.1⟩ ?_
      rintro n hn ⟨b,z,e,t⟩
      change z = V.ordered n b at e
      subst z
      obtain ⟨q,bq,_⟩ := step n b hn t
      exact ⟨q,_,rfl,bq⟩
    intro i hi
    obtain ⟨b,z,rfl,u⟩ := a _ hi
    exact ⟨b,u⟩
  obtain ⟨r,hr⟩ := V.relate V.omega (pres V).carrier (V.env w)
    (fun s => ∃ z, z = V.ordered (s 0) (s 1) ∧ V.atPair (s 2) (s 0) z) (by int16410)
  change V.Rel V.omega (pres V).carrier r
    (fun i b => ∃ z, z = V.ordered i b ∧ V.atPair w i z) at hr
  obtain ⟨f,hf,t⟩ := select hr (fun i hi => by
    obtain ⟨b,e⟩ := index _ hi
    exact ⟨b,((product_entry k _ _).mp (pair_domain hw e).2).2,_,rfl,e⟩)
  have read (i b) (hi : V.mem i V.omega) (e : V.atPair w i (V.ordered i b)) : V.app f i = b := by
    obtain ⟨z,rfl,a⟩ := t i hi
    exact (ordered_inj (M := V) ((map_at hw a).symm.trans (map_at hw e))).2
  have next (i) (hi : V.mem i V.omega) :
      Refines (first V) (V.app f (V.succ i)) (V.app f i) ∧
        Verdict V (pres V).edges R i (V.app f (V.succ i)) := by
    obtain ⟨b,e⟩ := index _ hi
    obtain ⟨q,d,u⟩ := step i b hi e
    rw [read _ _ hi e,read _ _ (V.laws.infinity.1.2 _ hi) d]
    exact u
  exact ⟨f,⟨hf,fun n hn => (next n hn).1.2.2⟩,
    read _ _ V.laws.infinity.1.1 run.1,fun n hn => (next n hn).2⟩

theorem fusion (hp : Valid V p) (R : V.obj) :
    ∃ q, Refines (first V) q p ∧ Ready V (pres V).edges R V.omega q := by
  obtain ⟨f,hf,e,t⟩ := run_decisions hp R
  obtain ⟨q,_,_,_,_,_,_,_,le⟩ := countably_closed hf
  exact ⟨q,e ▸ le _ V.laws.infinity.1.1,fun i hi =>
    down (t i hi) (le _ (V.laws.infinity.1.2 _ hi))⟩

theorem simultaneous (g : Generic (first V) G) (R : V.obj) :
    ∃ p ∈ G, ∀ i, V.mem i V.omega → ((∃ q ∈ G, V.atPair R i q) ↔
      ∃ r, V.atPair (pres V).edges p r ∧ V.atPair R i r) := by
  obtain ⟨d,hd⟩ := V.cut (pres V).carrier (push (pres V).edges (push R (V.env V.omega)))
    (fun s => Ready V (s 1) (s 2) (s 3) (s 0)) (by unfold Ready Verdict; int16410)
  obtain ⟨p,gp,u⟩ := meet_set g (d := d) (fun q h => by
    obtain ⟨r,e,t⟩ := fusion h R
    exact ⟨r,e,(hd _).mpr ⟨((pres V).valid _).mpr e.1,t⟩⟩)
  have vals : Ready V (pres V).edges R V.omega p := ((hd _).mp u).2
  refine ⟨p,gp,?_⟩
  intro i hi
  constructor
  · rintro ⟨q,hq,t⟩
    rcases vals _ hi with b|b
    · exact b
    · obtain ⟨r,_,rp,rq⟩ := g.directed _ gp _ hq
      exact (b r q (((pres V).edge _ _).mpr rp) (((pres V).edge _ _).mpr rq) t).elim
  · rintro ⟨r,l,t⟩
    exact ⟨r,g.weaker _ gp _ (((pres V).edge _ _).mp l),t⟩

end IU13B2.Dyadic
