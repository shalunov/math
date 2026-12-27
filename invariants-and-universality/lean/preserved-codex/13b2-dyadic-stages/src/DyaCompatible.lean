import DyaGrowth

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {s t u H K J f i : V.obj}

theorem add_point (A : Stock V) (m : V.Map f (C V) (C V)) (h : PairOK A s H)
    {x : V.obj} (hx : V.mem x (C V)) :
    ∃ K, PairOK A s K ∧ V.mem x K ∧ Compare V V.omega (C V) f s K s H := by
  obtain ⟨a,b⟩ := (A.handsets _).mp h.2.1
  refine ⟨V.adjoin H x,⟨h.1,(A.handsets _).mpr ⟨?_,finite_add b⟩,h.2.2⟩,
    (V.adjoin_iff _ _ _).mpr (.inr rfl),fun _ e => e,
    fun _ e => (V.adjoin_iff _ _ _).mpr (.inl e),(refl_compare A m h).2.2⟩
  intro y hy
  exact ((V.adjoin_iff _ _ _).mp hy).elim (a y) (fun e => e.symm ▸ hx)

theorem common_prefix (A : Stock V) (hs : PairOK A s H) (ht : PairOK A t K)
    (hu : PairOK A u J) (a : V.sub s u) (b : V.sub t u) :
    V.sub s t ∨ V.sub t s := by
  obtain ⟨l,hl,d⟩ := hs.2.2
  obtain ⟨n,hn,e⟩ := ht.2.2
  obtain ⟨p,_,terms,lim⟩ := hu.2.2
  have part {s t l n : V.obj} (g : V.mem s A.stems)
      (ds : Span V V.omega (C V) s l) (dt : Span V V.omega (C V) t n)
      (vs : V.sub s u) (vt : V.sub t u) (w : V.sub l n) : V.sub s t := by
    intro z hz
    obtain ⟨i,k,x,y,hi,hk,hx,hy,rfl⟩ := (A.table _).mp (((A.stemsets _).mp g).1 _ hz)
    obtain ⟨j,hj,r⟩ := dt.1 _ (w _ (ds.2 _ hi _ hk _ hx _ hy hz))
    obtain ⟨m,hm,maps⟩ := terms _ (lim _ hi _ hk _ hx _ hy (vs _ hz))
    obtain ⟨rfl,sub,_⟩ := maps.1 _ hk _ hx _ hy (vs _ hz)
    obtain ⟨v,hv,q,_⟩ := r.2.1 _ (zero_real V) (fun _ h => (V.laws.empty_spec _ h).elim)
    obtain ⟨rfl,_⟩ := maps.1 _ hj _ (zero_real V) _ hv (vt _ q)
    obtain ⟨c,hc,rw',_⟩ := r.2.1 _ hx sub
    obtain ⟨_,_,_,uniq⟩ := maps.2.1 _ hx sub
    have eq := (uniq _ hy (vs _ hz)).trans (uniq _ hc (vt _ rw')).symm
    subst c
    exact rw'
  rcases V.omega_ord.2.2 _ _ hl hn with h|h|h
  · subst n
    exact .inl (part hs.1 d e a b (fun _ g => g))
  · exact .inl (part hs.1 d e a b (V.omega_ord.2.1 _ hn _ h))
  · exact .inr (part ht.1 e d b a (V.omega_ord.2.1 _ hl _ h))

def Joinable (A : Stock V) (f s H t K : V.obj) :=
  ∃ u J, PairOK A u J ∧ Compare V V.omega (C V) f u J s H ∧ Compare V V.omega (C V) f u J t K

theorem join_one (A : Stock V) (m : V.Map f (C V) (C V)) (hs : PairOK A s H)
    (ht : PairOK A t K) (b : V.sub t s) :
    Joinable A f s H t K ↔ Compare V V.omega (C V) f s (V.sUnion (V.pair H K)) t K := by
  constructor
  · rintro ⟨u,J,_,p,q⟩
    refine ⟨b,fun _ e => (union_iff _ _ _ _).mpr (.inr e),?_⟩
    intro x hx
    obtain ⟨y,hy,e,test⟩ := q.2.2 _ hx
    exact ⟨y,hy,e,fun i hi no v hv o => test i hi no v hv (Out.mono p.1 o)⟩
  · intro d
    exact ⟨s,_,⟨hs.1,merge_family A.handsets hs.2.1 ht.2.1,hs.2.2⟩,
      ⟨fun _ e => e,fun _ e => (union_iff _ _ _ _).mpr (.inl e),(refl_compare A m hs).2.2⟩,d⟩

theorem compatibility (A : Stock V) (m : V.Map f (C V) (C V)) (hs : PairOK A s H)
    (ht : PairOK A t K) :
    Joinable A f s H t K ↔
      Compare V V.omega (C V) f s (V.sUnion (V.pair H K)) t K ∨
      Compare V V.omega (C V) f t (V.sUnion (V.pair K H)) s H := by
  have swap : Joinable A f s H t K ↔ Joinable A f t K s H :=
    ⟨fun ⟨u,J,a,p,q⟩ => ⟨u,J,a,q,p⟩,fun ⟨u,J,a,p,q⟩ => ⟨u,J,a,q,p⟩⟩
  constructor
  · intro h
    obtain ⟨u,J,a,p,q⟩ := h
    rcases common_prefix A hs ht a p.1 q.1 with b|b
    · exact .inr ((join_one A m ht hs b).mp (swap.mp ⟨u,J,a,p,q⟩))
    · exact .inl ((join_one A m hs ht b).mp ⟨u,J,a,p,q⟩)
  · rintro (d|d)
    · exact (join_one A m hs ht d.1).mpr d
    · exact swap.mpr ((join_one A m ht hs d.1).mpr d)

end IU13B2.Dyadic
