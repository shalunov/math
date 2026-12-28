import NativeSignedPair1634

/-! Literal positive and negative entries of the actual binary partial
functions. Disagreement is equivalent to incompatibility. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

open IU16410.Construct (join join_iff join_bound)
noncomputable section
variable {V : ZFCModel.{0}} {k X d e p q : V.obj}

def JoinSmall (V : ZFCModel.{0}) (k : V.obj) :=
  ∀ a b, small V k a → small V k b → small V k (join V a b)

theorem finite_join (V : ZFCModel.{0}) : JoinSmall V V.omega := by
  rintro a b ⟨_,u,i⟩ ⟨_,w,j⟩
  obtain ⟨k,l,e⟩ := finite_union (finite_of_le i u) (finite_of_le j w)
  exact ⟨k,l,IU16410.small_of_equinum e⟩

theorem count_join (V : ZFCModel.{0}) : JoinSmall V V.omegaOne :=
  fun _ _ a b => ⟨_,V.laws.omegaOne_spec.2.1,
    join_bound ⟨V.omega_card,.inl rfl⟩ (count_small a) (count_small b)⟩

theorem partial_union (j : JoinSmall V k) (u : Partial V X k p) (v : Partial V X k q)
    (ok : ∀ x y z, V.atPair p x y → V.atPair q x z → y = z) :
    Compatible (add V X k) p q := by
  let r := join V p q
  have sub : V.sub p r := fun _ h => (join_iff _ _ _ _).mpr (.inl h)
  have sub' : V.sub q r := fun _ h => (join_iff _ _ _ _).mpr (.inr h)
  suffices h : Partial V X k r from ⟨r,⟨h,u,sub⟩,h,v,sub'⟩
  obtain ⟨a,sa,wa,m⟩ := u
  obtain ⟨b,sb,wb,n⟩ := v
  have app {x y} (g : V.atPair r x y) : V.app r x = y := by
    apply V.laws.application r _ _ g
    intro z f
    rcases (join_iff _ _ _ _).mp f with h|h <;> rcases (join_iff _ _ _ _).mp g with t|t
    · exact (map_at m h).symm.trans (map_at m t)
    · exact ok _ _ _ h t
    · exact (ok _ _ _ t h).symm
    · exact (map_at n h).symm.trans (map_at n t)
  refine ⟨join V a b,fun _ h => ((join_iff _ _ _ _).mp h).elim (sa _) (sb _),j _ _ wa wb,?_,?_⟩
  · intro t ht
    rcases (join_iff _ _ _ _).mp ht with h|h
    · obtain ⟨x,hx,rfl⟩ := m.1 _ h
      exact ⟨x,(join_iff _ _ _ _).mpr (.inl hx),congrArg (V.ordered x) (app ht).symm⟩
    · obtain ⟨x,hx,rfl⟩ := n.1 _ h
      exact ⟨x,(join_iff _ _ _ _).mpr (.inr hx),congrArg (V.ordered x) (app ht).symm⟩
  · intro x hx
    rcases (join_iff _ _ _ _).mp hx with h|h
    · have l := sub _ (m.2 _ h).2
      rw [app l]
      exact ⟨(m.2 _ h).1,l⟩
    · have l := sub' _ (n.2 _ h).2
      rw [app l]
      exact ⟨(n.2 _ h).1,l⟩

def opposes (V : ZFCModel.{0}) (p t : V.obj) :=
  ∃ x y z, t = V.ordered x y ∧ V.mem y V.two ∧ y ≠ z ∧ V.atPair p x z

theorem signed_add (j : JoinSmall V k) (s : ∀ d, small V k d → V.AtMost d V.omega)
    (X : V.obj) : SignedOrder (add V X k) V.omega := by
  obtain ⟨Z,z⟩ := V.cartesian X V.two
  refine ⟨Z,fun p t => V.mem t p,opposes V,fun i j => DP.mem j i,?_,?_,?_,?_⟩
  · intro T C f g i u
    unfold opposes Ne
    apply DP.some
    apply DP.some
    apply DP.some
    apply DP.both (DP.eq u.up.up.up ((DF.here _).up.up.ordered (DF.here _).up))
    apply DP.both
    · slots1634
    apply DP.both
    · slots1634
    exact DP.atPair i.up.up.up (DF.here _).up.up (DF.here _)
  · rintro p ⟨D,_,l,m⟩
    have size := s _ l
    obtain ⟨T,t⟩ := V.cartesian D V.two
    have i : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
    refine ⟨⟨p,IU16410.ZFCModel.trans (graph_size m) size,fun _ h => h⟩,
      T,product_low t i size (bit_bound i),?_⟩
    rintro _ ⟨x,y,z,rfl,hy,_,u⟩
    exact (t _).mpr ⟨x,y,(pair_domain m u).1,hy,rfl⟩
  · rintro p ⟨_,_,_,m⟩ _ g ⟨x,y,z,rfl,_,ne,h⟩
    exact ne ((map_at m g).symm.trans (map_at m h))
  · intro p q hp hq bad
    by_contra no
    apply bad
    apply partial_union j hp hq
    intro x y w a b
    by_contra ne
    obtain ⟨D,sub,_,m⟩ := hp
    obtain ⟨u,v⟩ := pair_domain m a
    exact no ⟨_,(z _).mpr ⟨x,y,sub _ u,v,rfl⟩,a,x,y,w,rfl,v,ne,b⟩

theorem signed_prep (v : Scale V) : SignedOrder (prep v) V.omega :=
  signed_add (count_join V) (fun _ => count_small) _

theorem signed_grid (V : ZFCModel.{0}) (X : V.obj) : SignedOrder (add V X V.omega) V.omega :=
  signed_add (finite_join V) (fun _ ⟨_,h,b⟩ =>
    IU16410.ZFCModel.trans b (sub_bound (V.omega_ord.1 _ h))) X

theorem first_chain {v : Scale V} (D : Orders v) :
    Chain (prep v) V.omegaOne ∧ Chain D.first V.omegaOne := by
  have i : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩
  have step (P : Poset V) (s : SignedOrder P V.omega) :=
    signed_chain s i V.laws.omegaOne_spec V.laws.omegaTwo_spec v.first v.second
  exact ⟨step _ (signed_prep v),step _ (signed_pair i (signed_prep v) (signed_grid V D.largeGrid))⟩
end
end IU1634.Native
