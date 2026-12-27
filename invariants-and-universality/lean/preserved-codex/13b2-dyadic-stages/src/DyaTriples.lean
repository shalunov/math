import DyaForcing
/-! A prefix can be strengthened to decide a putative second condition and
cover its actual commitments. The dense triples are objects of V. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {A : Stock V} {N τ p q r s H t K u J : V.obj}

def Covers (V : ZFCModel.{0}) (p a : V.obj) :=
  ∃ s H, a = V.ordered s H ∧ ∀ x, V.mem x H → Has V p x

def Triple (A : Stock V) (z : V.obj) :=
  ∃ p a, Valid V p ∧ V.mem a A.Q ∧ Covers V p a ∧ z = V.ordered p a

def StepBelow (V : ZFCModel.{0}) (o c x y : V.obj) :=
  ∃ p q a b z, x = V.ordered p a ∧ y = V.ordered q b ∧ V.sub q p ∧
    z = V.ordered a b ∧ Edge V o c p z

theorem triple_iff (A : Stock V) (p s H : V.obj) :
    Triple A (V.ordered p (V.ordered s H)) ↔
      Valid V p ∧ PairOK A s H ∧ ∀ x, V.mem x H → Has V p x := by
  constructor
  · rintro ⟨q,b,h,k,⟨u,J,e,d⟩,w⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨h,(stock_pair _ _ _).mp k,d⟩
  · rintro ⟨h,k,d⟩
    exact ⟨_,_,h,(stock_pair _ _ _).mpr k,⟨_,_,rfl,d⟩,rfl⟩

theorem split_triple (A : Stock V) {z : V.obj} (h : Triple A z) :
    ∃ p s H, Valid V p ∧ PairOK A s H ∧ (∀ x, V.mem x H → Has V p x) ∧
      z = V.ordered p (V.ordered s H) := by
  obtain ⟨p,a,hp,m,⟨s,H,rfl,d⟩,rfl⟩ := h
  exact ⟨_,_,_,hp,(stock_pair _ _ _).mp m,d,rfl⟩

theorem step_iff (V : ZFCModel.{0}) (p s H q t K : V.obj) :
    StepBelow V V.omega (C V) (V.ordered p (V.ordered s H)) (V.ordered q (V.ordered t K)) ↔
      V.sub q p ∧ Compare V V.omega (C V) p s H t K := by
  constructor
  · rintro ⟨a,b,c,d,_,e,f,h,rfl,w⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) f
    exact ⟨h,(edge_pair _ _ _ _ _ _ _ _).mp w⟩
  · rintro ⟨h,w⟩
    exact ⟨_,_,_,_,_,rfl,rfl,h,rfl,(edge_pair _ _ _ _ _ _ _ _).mpr w⟩

theorem Tables.dense_name (L : Tables A) (c : Checked V (pres V).carrier A.Q N)
    (h : Forces (first V) (push τ (V.env N)) stableMem p) (hp : Valid V p) :
    ∃ q s H, Refines (first V) q p ∧ Triple A (V.ordered q (V.ordered s H)) ∧
      Matches (first V) q τ (V.app L.labelsMap (V.ordered s H)) := by
  obtain ⟨r,l,v,⟨_,_,e⟩,d⟩ := (stable_iff _ _ _ _).mp h p (IU11121.Forcing.self hp)
  obtain ⟨a,m,w⟩ := from_label c e
  obtain ⟨s,H,k,rfl⟩ := split_stock A m
  obtain ⟨sub,n,hn,j⟩ := (A.handsets _).mp k.2.1
  have sm : Count V H := trans (small_of_equinum j) (sub_bound (V.omega_ord.1 _ hn))
  obtain ⟨q,b,cov,_⟩ := extend_many l.1 sub sm (zero_real V)
  exact ⟨q,s,H,b.trans l,(triple_iff _ _ _ _).mpr ⟨b.1,k,cov⟩,
    (d.mono b).chain ((match_iff (pres V) b.1).mp (agree (pres V) b.1 w (L.checked _ m)))⟩

theorem trans_partial (hp : Valid V p) (h : Stem V V.omega (C V) s)
    (a : Compare V V.omega (C V) p s H t K)
    (b : Compare V V.omega (C V) p t K u J) :
    Compare V V.omega (C V) p s H u J := by
  refine ⟨fun _ e => a.1 _ (b.1 _ e),fun _ e => a.2.1 _ (b.2.1 _ e),?_⟩
  intro x hx
  obtain ⟨y,hy,r,d⟩ := b.2.2 _ hx
  obtain ⟨z,_,w,e⟩ := a.2.2 _ (b.2.1 _ hx)
  have eq := hp.2.1 x z y w r
  subst z
  refine ⟨y,hy,r,?_⟩
  intro i hi no v hv out
  by_cases k : Active V V.omega (C V) t i x
  · obtain ⟨l,hl,ow⟩ := k
    have u := out_unique h hi (Out.mono a.1 ow) out
    subst l
    exact d i hi no v hv ow
  · exact e i hi k v hv out

def tripleOrder (A : Stock V) : IU11121.Forcing.Order V.toSets where
  valid := Triple A
  below := StepBelow V V.omega (C V)
  refl := by
    intro x h
    obtain ⟨p,s,H,hp,_,cov,rfl⟩ := split_triple A h
    refine (step_iff _ _ _ _ _ _ _).mpr ⟨fun _ e => e,fun _ e => e,fun _ e => e,?_⟩
    intro x hx
    obtain ⟨y,e⟩ := cov x hx
    exact ⟨_,(inputs hp e).2,e,fun _ _ no v hv o => (no ⟨v,hv,o⟩).elim⟩
  trans := by
    intro x y z hx hy hz e d
    obtain ⟨p,s,H,hp,hs,_,rfl⟩ := split_triple A hx
    obtain ⟨q,t,K,_,_,_,rfl⟩ := split_triple A hy
    obtain ⟨r,u,J,_,_,_,rfl⟩ := split_triple A hz
    obtain ⟨a,b⟩ := (step_iff _ _ _ _ _ _ _).mp e
    obtain ⟨c,w⟩ := (step_iff _ _ _ _ _ _ _).mp d
    exact (step_iff _ _ _ _ _ _ _).mpr
      ⟨fun _ h => a _ (c _ h),trans_partial hp hs.2.2 b (w.mono a)⟩

theorem triple_presentation (A : Stock V) : Nonempty (Presentation (tripleOrder A)) := by
  obtain ⟨P,f⟩ := V.relate (pres V).carrier A.Q (V.env A.Q)
    (fun s => Covers V (s 0) (s 1)) (by unfold Covers Has; int16410)
  change V.Rel (pres V).carrier A.Q P (Covers V) at f
  have val (z) : V.mem z P ↔ Triple A z := by
    constructor
    · intro h
      obtain ⟨p,a,hp,ha,rfl⟩ := f.1 _ h
      exact ⟨p,a,((pres V).valid _).mp hp,ha,(f.2 _ _ hp ha).mp h,rfl⟩
    · rintro ⟨p,a,hp,ha,d,rfl⟩
      exact (f.2 _ _ (((pres V).valid _).mpr hp) ha).mpr d
  obtain ⟨L,d⟩ := V.relate P P (push V.omega (V.env (C V)))
    (fun s => StepBelow V (s 2) (s 3) (s 0) (s 1))
    (by unfold StepBelow; repeat first | apply dEdge | apply D.orderedEq | apply D.sub | apply D.both | apply D.some)
  change V.Rel P P L (StepBelow V V.omega (C V)) at d
  refine ⟨P,L,val,?_⟩
  intro p q
  constructor
  · intro h
    obtain ⟨x,y,hx,hy,e⟩ := d.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨(val _).mp hx,(val _).mp hy,(d.2 _ _ hx hy).mp h⟩
  · exact fun h => (d.2 _ _ ((val _).mpr h.1) ((val _).mpr h.2.1)).mpr h.2.2

end IU13B2.Dyadic
