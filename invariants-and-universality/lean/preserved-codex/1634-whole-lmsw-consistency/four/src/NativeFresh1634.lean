import NativePowerUpper1634

/-! Two prescribed rows of the literal finite grid are separated at
a common fresh column in the actual projected generic. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {G : Set V.obj} {X A i j q : V.obj}

def splitAt (V : ZFCModel.{0}) (i j q : V.obj) :=
  ∃ n, V.mem n V.omega ∧ V.atPair q (V.ordered i n) V.one ∧ V.atPair q (V.ordered j n) V.empty

theorem grid_split (d : V.Product A V.omega X) (hi : V.mem i A) (hj : V.mem j A)
    (ne : i ≠ j) (hq : (add V X V.omega).valid q) :
    ∃ r, Refines (add V X V.omega) r q ∧ splitAt V i j r := by
  have hq' := hq
  obtain ⟨D,l,⟨u,hu,sz⟩,m⟩ := hq'
  obtain ⟨S,jj,k⟩ := image_sub (fieldDF V true) D V.omega (by
    intro t ht
    obtain ⟨x,y,_,hy,rfl⟩ := (d _).mp (l _ ht)
    change V.mem (π₁ V (V.ordered x y)) V.omega
    rwa [π₁_pair])
  have fresh : ∃ n, V.mem n V.omega ∧ ¬V.mem n S := by
    by_contra no
    apply smaller V.omega_card hu
    refine IU16410.ZFCModel.trans (sub_bound (b:=S) ?_) (IU16410.ZFCModel.trans k sz)
    exact fun _ h => Classical.byContradiction fun b => no ⟨_,h,b⟩
  obtain ⟨n,hn,f⟩ := fresh
  let a := V.ordered i n
  let b := V.ordered j n
  have ab : a ≠ b := fun e => ne (ordered_inj (M:=V) e).1
  have da := (d _).mpr ⟨i,n,hi,hn,rfl⟩
  have db := (d _).mpr ⟨j,n,hj,hn,rfl⟩
  have ha : V.mem a (V.pair a b) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have hb : V.mem b (V.pair a b) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨R,g⟩ := V.defineRel (V.pair a b) V.two
    (fun x y => (x = a ∧ y = V.one) ∨ (x = b ∧ y = V.empty)) (by slots1634)
  obtain ⟨p,pm,s⟩ := select g (by
    intro x hx
    rcases (V.laws.pair_spec _ _ _).mp hx with rfl|rfl
    · exact ⟨_,(two_tags V).2.1,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,(two_tags V).1,.inr ⟨rfl,rfl⟩⟩)
  have pa := ((s _ ha).resolve_right fun h => ab h.1).2
  have pb := ((s _ hb).resolve_left fun h => ab h.1.symm).2
  have fin : small V V.omega (V.pair a b) := by
    have sub : V.sub (V.pair a b) (V.sUnion (V.pair (V.singleton a) (V.singleton b))) := by
      intro z hz
      rw [union_read,V.singleton_iff_mem,V.singleton_iff_mem]
      exact (V.laws.pair_spec _ _ _).mp hz
    obtain ⟨r,hr,e⟩ := finite_sub sub (finite_union (V.finite_single a) (V.finite_single b))
    exact ⟨r,hr,IU16410.small_of_equinum e⟩
  have hp : Partial V X V.omega p := ⟨_,fun _ h =>
    ((V.laws.pair_spec _ _ _).mp h).elim (fun e => e.symm ▸ da) (fun e => e.symm ▸ db),fin,pm⟩
  obtain ⟨r,rq,rp⟩ := partial_union (finite_join V) hq hp (by
    intro x y z w t
    have e := (pair_domain m w).1
    have v := (pair_domain pm t).1
    apply False.elim
    apply f
    apply (jj _).mpr
    rcases (V.laws.pair_spec _ _ _).mp v with rfl|rfl
    · exact ⟨_,e,π₁_pair _ _ _⟩
    · exact ⟨_,e,π₁_pair _ _ _⟩)
  exact ⟨r,rq,n,hn,rp.2.2 _ (pa ▸ (pm.2 _ ha).2),rp.2.2 _ (pb ▸ (pm.2 _ hb).2)⟩

def rowBit (V : ZFCModel.{0}) (G : Set V.obj) (i n : V.obj) :=
  ∃ q ∈ G, V.atPair q (V.ordered i n) V.one

theorem row_diff (d : V.Product A V.omega X) (g : Generic (add V X V.omega) G)
    (hi : V.mem i A) (hj : V.mem j A) (ne : i ≠ j) :
    ∃ n, V.mem n V.omega ∧ rowBit V G i n ∧ ¬ rowBit V G j n := by
  obtain ⟨p,hp⟩ := g.nonempty
  have test : DP (singleC V) (splitAt V i j) := by unfold splitAt; slots1634
  obtain ⟨q,hq,n,hn,l,k⟩ := g.meet_below hp (ground_decides (add_coded _ _ _) g test)
    fun _ h => grid_split d hi hj ne h.1
  refine ⟨n,hn,⟨_,hq,l⟩,?_⟩
  rintro ⟨t,ht,u⟩
  obtain ⟨r,_,a,b⟩ := g.directed _ hq _ ht
  obtain ⟨_,_,_,m⟩ := a.1
  exact (two_tags V).2.2 ((map_at m (a.2.2 _ k)).symm.trans (map_at m (b.2.2 _ u)))
end
end IU1634.Native
