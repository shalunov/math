import FirstInternalCount
/-! The little first order interpreted by a roster of a transitive
fragment, using domain injections in that fragment. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {U A X S p q x : V.obj}

def LocalCondition (V : ZFCModel.{0}) (U X p : V.obj) :=
  V.mem p U ∧
  (∀ t, V.mem t p → ∃ x y, V.mem x X ∧ V.mem y X ∧ t = V.ordered x y) ∧
  (∀ x y z, V.atPair p x y → V.atPair p x z → y = z) ∧
  (∃ A, SmallIn V U A ∧ ∀ x, V.mem x A ↔ Has V p x) ∧
  ∀ x, V.mem x X → Eventual V V.omega x → V.atPair p x V.empty

structure Roster (V : ZFCModel.{0}) (U X S : V.obj) : Prop where
  model : Fragment V U
  space : V.mem X U
  points : ∀ x, V.mem x X ↔ V.mem x U ∧ V.mem x (C V)
  order : V.mem S U
  entries : ∀ p, V.mem p S ↔ LocalCondition V U X p

theorem Roster.sub (R : Roster V U X S) : V.sub S (pres V).carrier := by
  intro p hp
  obtain ⟨_,g,w,⟨A,a,t⟩,d⟩ := (R.entries _).mp hp
  apply ((pres V).valid _).mpr
  refine ⟨?_,w,⟨A,a.count,t⟩,?_⟩
  · intro b m
    obtain ⟨i,j,k,l,rfl⟩ := g _ m
    exact ⟨_,_,((R.points _).mp k).2,((R.points _).mp l).2,rfl⟩
  · exact fun x hx e => d x ((R.points _).mpr ⟨R.model.dyadic hx e,hx⟩) e

theorem Roster.ok (R : Roster V U X S) (hp : V.mem p S) : Valid V p :=
  ((pres V).valid _).mp (R.sub _ hp)

theorem Roster.union_mem (R : Roster V U X S) (hp : V.mem p S) (hq : V.mem q S)
    (d : ¬ Clash V p q) : V.mem (V.sUnion (V.pair p q)) S := by
  have k := (graph_union (R.ok hp) (R.ok hq) d).1
  obtain ⟨a,g,_,⟨A,u,r⟩,v⟩ := (R.entries _).mp hp
  obtain ⟨b,h,_,⟨B,w,t⟩,_⟩ := (R.entries _).mp hq
  apply (R.entries _).mpr
  refine ⟨R.model.merge a b,fun z e => ((union_iff _ _ _ _).mp e).elim (g z) (h z),k.2.1,
    ⟨_,small_union R.model u w,?_⟩,fun x hx e => (union_iff _ _ _ _).mpr (.inl (v x hx e))⟩
  intro x
  rw [union_iff,r,t]
  constructor
  · rintro (⟨y,m⟩|⟨y,m⟩)
    · exact ⟨y,(union_iff _ _ _ _).mpr (.inl m)⟩
    · exact ⟨y,(union_iff _ _ _ _).mpr (.inr m)⟩
  · rintro ⟨y,m⟩
    exact ((union_iff _ _ _ _).mp m).imp (fun z => ⟨y,z⟩) (fun z => ⟨y,z⟩)

theorem Roster.hit (R : Roster V U X S) (hp : V.mem p S) (hx : V.mem x X) :
    ∃ q, V.mem q S ∧ V.sub p q ∧ Has V q x := by
  by_cases k : Has V p x
  · exact ⟨p,hp,fun _ t => t,k⟩
  obtain ⟨i,r⟩ := (R.points _).mp hx
  obtain ⟨b,l,e⟩ := single (R.ok hp) r (zero_real V) k
  obtain ⟨m,g,_,⟨A,u,t⟩,z⟩ := (R.entries _).mp hp
  let q := V.adjoin p (V.ordered x V.empty)
  have h : V.sub p q := fun _ w => (V.adjoin_iff _ _ _).mpr (.inl w)
  have y : V.atPair q x V.empty := (V.adjoin_iff _ _ _).mpr (.inr rfl)
  have upper : V.sub q b := fun _ w => ((V.adjoin_iff _ _ _).mp w).elim (l.2.2 _)
    (fun eq => eq.symm ▸ e)
  have val : Valid V b := l.1
  have ix := R.model.ordered i R.model.empty
  have ix' := (R.points _).mpr ⟨R.model.empty,zero_real V⟩
  refine ⟨q,(R.entries _).mpr ⟨R.model.merge m (R.model.pair ix ix),?_,
    fun a j v c d => val.2.1 a j v (upper _ c) (upper _ d),
    ⟨_,small_union R.model u (small_single R.model i),?_⟩,
    fun _ a d => h _ (z _ a d)⟩,h,_,y⟩
  · intro w d
    exact ((V.adjoin_iff _ _ _).mp d).elim (g w) (fun eq => ⟨_,_,hx,ix',eq⟩)
  · intro a
    rw [union_iff,t]
    constructor
    · rintro (⟨j,c⟩|c)
      · exact ⟨j,h _ c⟩
      · have eq : a = x := ((V.laws.pair_spec _ _ _).mp c).elim id id
        exact ⟨_,eq.symm ▸ y⟩
    · rintro ⟨j,c⟩
      rcases (V.adjoin_iff _ _ _).mp c with d|d
      · exact .inl ⟨j,d⟩
      · exact .inr ((V.laws.pair_spec _ _ _).mpr (.inl (ordered_inj (M := V) d).1))

theorem Roster.domain (R : Roster V U X S) (hp : V.mem p S) :
    ∃ A, V.mem A U ∧ ∀ x, V.mem x A ↔ Has V p x := by
  obtain ⟨A,u,r⟩ := ((R.entries _).mp hp).2.2.2.1
  exact ⟨A,u.1,r⟩

end IU13B2.Dyadic.FirstTrace
