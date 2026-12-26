import IUFixedDensities
import IUFixedCertificates
import IUFixedMarked
import IUFixedEdges

/-!
# Well-founded recursion for the actual extension

The relation may only be well founded at the given filter. A ground
certificate assigns partial names at conditions. After collection, every
admissible index has some such name. Meeting two decision sets suffices
for existence and uniqueness of their values along the filter.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace Collapse
variable {M c R U : Z} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ densitySentences, s.Realize M []) (hw : ZFSet.omega ∈ M)
    (hR : R ∈ M) (hU : U ∈ M)
    (mono : ∀ j i : ℕ, ∀ p q : P.Conditions,
      pair (pair (nat j) (nat i)) p.val ∈ R → P.le q p → pair (pair (nat j) (nat i)) q.val ∈ R)
    (valid : Cert.Valid M P.carrier P.orderCode ZFSet.omega R U)
    (full : ∀ i ∈ ZFSet.omega, ∀ p ∈ P.carrier, ∀ X ∈ M,
      Cert.Valid M P.carrier P.orderCode ZFSet.omega R X →
      (∃ t ∈ M, pair (pair i p) t ∈ X) → ∃ t ∈ M, pair (pair i p) t ∈ U)
    {G : Set P.Conditions} (hG : Generic P G)
    (edge : ∀ j i : ℕ, (∃ p ∈ G, pair (pair (nat j) (nat i)) p.val ∈ R) ↔
      j ≠ i ∧ nat (Nat.pair j j) ∈ c ∧ nat (Nat.pair j i) ∈ c)
    (wf : WellFounded (fun i j => i ≠ j ∧ nat (Nat.pair i j) ∈ c))

theorem index {u : Z} (hu : u ∈ ZFSet.omega) : ∃ n, nat n = u := by
  rw [omega_eq_nat_range] at hu
  exact mem_range.mp hu

include hM h hw hR hU mono valid full in
theorem extend (i : ℕ) (p : P.Conditions)
    (clear : ∀ q : P.Conditions, P.le q p →
      ¬ Blocked M P.carrier P.orderCode ZFSet.omega R U (nat i) q.val) :
    ∃ t ∈ M, pair (pair (nat i) p.val) t ∈ U := by
  have B := hM.checkFragment P
  obtain ⟨t,ht,eq⟩ := newName P hM h hw hR hU (nat_omega i) p
  let x := pair (pair (nat i) p.val) t
  have hx : x ∈ M := B.pair (B.pair (P.down hw (nat_omega i)) (P.down P.carrier_mem p.property)) ht
  let X := U ∪ ({x} : Z)
  have sub {z : Z} (hz : z ∈ U) : z ∈ X := mem_union.mpr (.inl hz)
  refine full _ (nat_omega i) _ p.property X (B.union hU (B.singleton hx)) ?_
    ⟨t,ht,mem_union.mpr (.inr (mem_singleton.mpr rfl))⟩
  intro a ha b hb d hd hentry
  rcases mem_union.mp hentry with old | fresh
  · obtain ⟨left,right⟩ := valid a ha b hb d hd old
    constructor
    · intro e he
      obtain ⟨j,hj,r,hr,s,hs,v,hv,e1,e2,e3,e4,e5⟩ := left e he
      exact ⟨j,hj,r,hr,s,hs,v,hv,e1,e2,e3,e4,sub e5⟩
    · intro j hj q hq le hji
      obtain ⟨r,hr,s,hs,v,hv,e1,e2,e3,e4⟩ := right _ hj _ hq le hji
      exact ⟨r,hr,s,hs,v,hv,e1,e2,sub e3,e4⟩
  · have he : pair (pair a b) d = pair (pair (nat i) p.val) t := mem_singleton.mp fresh
    obtain ⟨e1,ed⟩ := pair_inj.mp he
    obtain ⟨ea,eb⟩ := pair_inj.mp e1
    subst a b d
    constructor
    · intro e he
      obtain ⟨j,hj,r,hr,s,hs,v,hv,e1,e2,e3,e4,e5⟩ := (eq e).mp he
      exact ⟨j,hj,r,hr,s,hs,v,hv,e1,e2,e3,e4,sub e5⟩
    · intro j hj q hq le hji
      obtain ⟨k,rfl⟩ := index hj
      have avail : Available M P.carrier P.orderCode U (nat k) q := by
        by_contra hn
        exact clear ⟨q,hq⟩ le ⟨_,hj,hji,hn⟩
      obtain ⟨r,hr,s,hs,v,hv,rq,rs,entry⟩ := avail
      exact ⟨r,hr,s,hs,v,hv,rq,rs,sub entry,(eq _).mpr
        ⟨_,hj,r,hr,s,hs,v,hv,rfl,P.trans (p := ⟨r,hr⟩) (q := ⟨q,hq⟩) rq le,
          mono k i ⟨q,hq⟩ ⟨r,hr⟩ hji rq,rs,entry⟩⟩

def Value (G : Set P.Conditions) (U : Z) (i : ℕ) (x : Z) : Prop :=
  ∃ p ∈ G, ∃ v ∈ M, pair (pair (nat i) p.val) v ∈ U ∧ x = val P G v

include hM h hw hU mono valid hG edge
include hR full wf in
theorem total (i : ℕ) : ∃ x, Value P G U i x := by
  induction i using wf.induction with
  | h i ih =>
    obtain ⟨p,hp,hp'⟩ := meetBlocked P hM h hw hR hU hG (nat_omega i)
    rcases hp' with bad | clear
    · obtain ⟨j,hj,hji,hn⟩ := bad
      obtain ⟨k,rfl⟩ := index hj
      obtain ⟨ne,_,bit⟩ := (edge k i).mp ⟨p,hp,hji⟩
      obtain ⟨_,s,hs,v,hv,entry,_⟩ := ih k ⟨ne,bit⟩
      obtain ⟨r,_,rp,rs⟩ := hG.directed hp hs
      exact (hn ⟨_,r.property,_,s.property,v,hv,rp,rs,entry⟩).elim
    · obtain ⟨t,ht,entry⟩ := extend P hM h hw hR hU mono valid full i p clear
      exact ⟨_,p,hp,t,ht,entry,rfl⟩

theorem hit {i j : ℕ} {x : Z}
    (hx : Value P G U i x) (ne : j ≠ i) (mark : nat (Nat.pair j j) ∈ c)
    (bit : nat (Nat.pair j i) ∈ c) : ∃ y ∈ x, Value P G U j y := by
  obtain ⟨p,hp,t,ht,entry,rfl⟩ := hx
  obtain ⟨q,hq,hji⟩ := (edge j i).mpr ⟨ne,mark,bit⟩
  obtain ⟨r,hr,d⟩ := meetChild P hM h hw hU hG (nat_omega j) ht
  rcases d with hit | avoid
  · obtain ⟨s,hs,v,hv,rs,he,htv⟩ := hit
    exact ⟨_, (mem_val P G _ _).mpr ⟨v,r,htv,hr,rfl⟩,⟨s,hs⟩,hG.upward hr rs,v,hv,he,rfl⟩
  · obtain ⟨a,ha,ap,aq⟩ := hG.directed hp hq
    obtain ⟨b,_,ba,br⟩ := hG.directed ha hr
    obtain ⟨d,hd,s,hs,v,hv,db,ds,he,htv⟩ :=
      (valid _ (nat_omega i) _ p.property _ ht entry).2 _ (nat_omega j) _ b.property
        (P.trans ba ap) (mono j i q b hji (P.trans ba aq))
    exact (avoid ⟨d,hd⟩ (P.trans db br) ⟨s,hs,v,hv,ds,he,htv⟩).elim

omit hM h hw hU mono in
theorem read {i : ℕ} {x y : Z} (hx : Value P G U i x) (hy : y ∈ x) :
    ∃ j, j ≠ i ∧ nat (Nat.pair j j) ∈ c ∧ nat (Nat.pair j i) ∈ c ∧ Value P G U j y := by
  obtain ⟨p,_,t,ht,entry,rfl⟩ := hx
  obtain ⟨v,r,hv,hr,rfl⟩ := (mem_val P G _ _).mp hy
  obtain ⟨j,hj,a,_,s,hs,b,hb,eq,_,hji,rs,he⟩ :=
    (valid _ (nat_omega i) _ p.property _ ht entry).1 _ hv
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  obtain ⟨k,rfl⟩ := index hj
  obtain ⟨ne,mark,bit⟩ := (edge k i).mp ⟨r,hr,hji⟩
  exact ⟨k,ne,mark,bit,⟨s,hs⟩,hG.upward hr rs,v,hb,he,rfl⟩

include wf in
theorem unique (i : ℕ) : ∀ x y, Value P G U i x → Value P G U i y → x = y := by
  induction i using wf.induction with
  | h i ih =>
    have sub (x y : Z) (hx : Value P G U i x) (hy : Value P G U i y) : x ⊆ y := by
      intro z hz
      obtain ⟨j,ne,mark,bit,hz'⟩ := read P valid hG edge hx hz
      obtain ⟨b,hb,hb'⟩ := hit P hM h hw hU mono valid hG edge hy ne mark bit
      rwa [ih j ⟨ne,bit⟩ z b hz' hb']
    exact fun x y hx hy => ZFSet.ext fun _ => ⟨fun hz => sub x y hx hy hz,fun hz => sub y x hy hx hz⟩

end Collapse
open Collapse

theorem collapse_of_sentences {M : Z} (P : InternalForcing M) (hM : ModelsGround M)
    (hd : ∀ s ∈ densitySentences, s.Realize M [])
    (he : ∀ s ∈ edgeSentences, s.Realize M [])
    (hk : ∀ s ∈ certificateSentences, s.Realize M [])
    (hg : ∀ s ∈ markedSentences, s.Realize M [])
    (hp : ∀ s ∈ poolSentences, s.Realize M [])
    (ht : ∀ s ∈ tableSentences, s.Realize M [])
    (hn : ∀ s ∈ nameSentences, s.Realize M [])
    (hw : ZFSet.omega ∈ M)
    (hb : ∀ s ∈ powerSentences, s.Realize M [])
    (hm : ∀ s ∈ moveSentences, s.Realize M [])
    {G : Set P.Conditions} (hG : Generic P G) : Counted.Recursion (extension P G) := by
  intro c hc wf
  obtain ⟨R,hR,mono,edge⟩ := edges_of_sentences P hM he hp hw hG hc
  obtain ⟨U,hU,valid,full⟩ := certificates_of_sentences P hM hk hw hR
  obtain ⟨d,hD,eq⟩ := marked_of_sentences P hM hg hp hw hG (extension_bounded P hM ht hw hG hn hb)
    (extension_val P hM ht G hm) hc hU
  have spec (x : Z) (i : ℕ) :
      pair x (nat i) ∈ d ↔ nat (Nat.pair i i) ∈ c ∧ Value P G U i x := by
    rw [eq]
    constructor
    · rintro ⟨j,mark,p,hp,v,hv,entry,e⟩
      obtain ⟨rfl,he⟩ := pair_inj.mp e
      obtain rfl := nat_injective he
      exact ⟨mark,p,hp,v,hv,entry,rfl⟩
    · rintro ⟨mark,p,hp,v,hv,entry,rfl⟩
      exact ⟨i,mark,p,hp,v,hv,entry,rfl⟩
  refine ⟨d,hD,?_,?_,?_⟩
  · intro e hm
    obtain ⟨i,mark,_,_,_,_,_,e⟩ := (eq e).mp hm
    exact ⟨i,mark,_,e⟩
  · intro i mark
    obtain ⟨x,hx⟩ := total P hM hd hw hR hU mono valid full hG edge wf i
    exact ⟨x,(spec _ _).mpr ⟨mark,hx⟩⟩
  · intro i x hx y
    have value := ((spec x i).mp hx).2
    constructor
    · intro hy
      obtain ⟨j,ne,mark,bit,vy⟩ := read P valid hG edge value hy
      exact ⟨j,ne,bit,(spec y j).mpr ⟨mark,vy⟩⟩
    · rintro ⟨j,ne,bit,hy⟩
      obtain ⟨mark,vy⟩ := (spec y j).mp hy
      obtain ⟨b,hb,vb⟩ := hit P hM hd hw hU mono valid hG edge value ne mark bit
      rwa [unique P hM hd hw hU mono valid hG edge wf j y b vy vb]

end IU1082.Conventional
