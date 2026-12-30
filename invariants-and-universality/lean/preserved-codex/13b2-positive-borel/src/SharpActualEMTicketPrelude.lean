import SharpActualEMWordFamily

/- Compatibility excerpt, layer 10 SharpActualCanonicalTermTickets.lean, lines 317–514.
   Replace this entire file with import SharpActualCanonicalTermTickets in the full closure. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Wellordering of the actual internal carrier by a literal internal relation.
Its least-element clause quantifies over the model's sets, not ambient subsets. -/
structure SharpActualSetWellorder (V : ZFCModel.{0}) (X R : V.obj) : Prop where
  irrefl : ∀ x, V.mem x X → ¬ V.atPair R x x
  trans : ∀ x y z, V.mem x X → V.mem y X → V.mem z X →
    V.atPair R x y → V.atPair R y z → V.atPair R x z
  linear : ∀ x y, V.mem x X → V.mem y X → x = y ∨ V.atPair R x y ∨ V.atPair R y x
  least : ∀ S, V.sub S X → (∃ x, V.mem x S) →
    ∃ x, V.mem x S ∧ ∀ y, V.mem y S → x = y ∨ V.atPair R x y

def sharpCanonicalTicket (V : ZFCModel.{0}) (T R F x i : V.obj) : Prop :=
  V.atPair F i x ∧ ∀ j, V.mem j T → V.atPair F j x → i = j ∨ V.atPair R i j

theorem sharp_canonical_ticket_def (V : ZFCModel.{0}) (T R F x i : Nat) :
    V.D (fun s => sharpCanonicalTicket V (s T) (s R) (s F) (s x) (s i)) := by
  unfold sharpCanonicalTicket
  exact (D.atPair V F i x).both (D.every ((D.atom V 0 (T+1)).imp
    ((D.atPair V (F+1) 0 (x+1)).imp ((D.equal V (i+1) 0).either (D.atPair V (R+1) (i+1) 0)))))

theorem sharp_actual_least_ticket_map {T R F D : V.obj}
    (wo : SharpActualSetWellorder V T R) (fm : V.Map F T D)
    (cover : ∀ x, V.mem x D → ∃ i, V.mem i T ∧ V.atPair F i x) :
    ∃ K, V.Map K D T ∧ V.InjOn K D ∧
      ∀ x i, V.atPair K x i ↔ V.mem x D ∧ V.mem i T ∧ sharpCanonicalTicket V T R F x i := by
  have ex (x : V.obj) (xd : V.mem x D) : ∃ i, V.mem i T ∧ sharpCanonicalTicket V T R F x i := by
    obtain ⟨Y,rY⟩ := V.cut T (push F (V.env x))
      (fun s => V.atPair (s 1) (s 0) (s 2)) (IU16410.ZFCModel.D.atPair V 1 0 2)
    change ∀ i, V.mem i Y ↔ V.mem i T ∧ V.atPair F i x at rY
    obtain ⟨i,it,ix⟩ := cover x xd
    obtain ⟨j,jy,least⟩ := wo.least Y (fun _ h => ((rY _).mp h).1) ⟨i,(rY _).mpr ⟨it,ix⟩⟩
    exact ⟨j,((rY _).mp jy).1,((rY _).mp jy).2,fun k kt kx => least k ((rY _).mpr ⟨kt,kx⟩)⟩
  have unique (x i j : V.obj) (it : V.mem i T) (jt : V.mem j T)
      (ix : sharpCanonicalTicket V T R F x i) (jx : sharpCanonicalTicket V T R F x j) : i = j := by
    rcases ix.2 j jt jx.1 with eq|lt
    · exact eq
    rcases jx.2 i it ix.1 with eq|gt
    · exact eq.symm
    · exact (wo.irrefl i it (wo.trans i j i it jt it lt gt)).elim
  let w := push T (push R (V.env F))
  obtain ⟨K,r⟩ := V.relate D T w
    (fun s => sharpCanonicalTicket V (s 2) (s 3) (s 4) (s 0) (s 1))
    (by change V.D (fun s => sharpCanonicalTicket V (s 5) (s 6) (s 7) (s 0) (s 1));
        exact sharp_canonical_ticket_def V 5 6 7 0 1)
  change V.Rel D T K (sharpCanonicalTicket V T R F) at r
  obtain ⟨km,kr⟩ := r.map (fun x xd => by
    obtain ⟨i,it,ix⟩ := ex x xd
    exact ⟨i,it,ix,fun y yt ys => (unique x i y it yt ix ys).symm⟩)
  refine ⟨K,km,?_,?_⟩
  · intro x y xd yd h
    have u := (kr _ xd).1
    have v := (kr _ yd).1
    exact (map_at fm u).symm.trans (map_at fm (h.symm ▸ v))
  · intro x i
    exact ⟨fun e => by
      have h := pair_domain km e
      exact ⟨h.1,h.2,(r.2 _ _ h.1 h.2).mp e⟩,
      fun ⟨xd,it,ix⟩ => (r.2 _ _ xd it).mpr ix⟩

/-- The order on newly defined rows is pulled back from the unique minimal
literal operation ticket. Least-element preservation is witnessed by genuine
model-coded range and fibre cuts. -/
theorem sharp_actual_ticket_pullback_wellorder {T R F D : V.obj}
    (wo : SharpActualSetWellorder V T R) (fm : V.Map F T D)
    (cover : ∀ x, V.mem x D → ∃ i, V.mem i T ∧ V.atPair F i x) :
    ∃ S K, SharpActualSetWellorder V D S ∧ V.Map K D T ∧
      (∀ x i, V.atPair K x i ↔ V.mem x D ∧ V.mem i T ∧ sharpCanonicalTicket V T R F x i) ∧
      ∀ x y, V.atPair S x y ↔ V.mem x D ∧ V.mem y D ∧ V.atPair R (V.app K x) (V.app K y) := by
  obtain ⟨K,km,ki,kr⟩ := sharp_actual_least_ticket_map wo fm cover
  obtain ⟨S,r⟩ := V.relate D D (push R (V.env K)) (fun s =>
    ∃ i j, V.atPair (s 3) (s 0) i ∧ V.atPair (s 3) (s 1) j ∧ V.atPair (s 2) i j) (by int16410)
  change V.Rel D D S (fun x y => ∃ i j, V.atPair K x i ∧ V.atPair K y j ∧ V.atPair R i j) at r
  have rs (x y : V.obj) : V.atPair S x y ↔ V.mem x D ∧ V.mem y D ∧ V.atPair R (V.app K x) (V.app K y) := by
    exact ⟨fun h => by
      have sort := r.1 _ h
      obtain ⟨i,j,xd,yd,eq⟩ := sort
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨u,v,ku,kv,uv⟩ := (r.2 _ _ xd yd).mp h
      exact ⟨xd,yd,(map_at km ku).symm ▸ (map_at km kv).symm ▸ uv⟩,
      fun ⟨xd,yd,e⟩ => (r.2 _ _ xd yd).mpr ⟨_,_,(km.2 x xd).2,(km.2 y yd).2,e⟩⟩
  refine ⟨S,K,⟨?_,?_,?_,?_⟩,km,kr,rs⟩
  · intro x xd e
    exact wo.irrefl _ (km.2 _ xd).1 ((rs _ _).mp e).2.2
  · intro x y z xd yd zd xy yz
    exact (rs _ _).mpr ⟨xd,zd,wo.trans _ _ _ (km.2 _ xd).1 (km.2 _ yd).1 (km.2 _ zd).1
      ((rs _ _).mp xy).2.2 ((rs _ _).mp yz).2.2⟩
  · intro x y xd yd
    rcases wo.linear _ _ (km.2 _ xd).1 (km.2 _ yd).1 with e|e|e
    · exact .inl (ki _ _ xd yd e)
    · exact .inr (.inl ((rs _ _).mpr ⟨xd,yd,e⟩))
    · exact .inr (.inr ((rs _ _).mpr ⟨yd,xd,e⟩))
  · intro X sub ex
    obtain ⟨Y,ry⟩ := V.cut T (push X (V.env K))
      (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0))
      (IU16410.ZFCModel.D.some ((IU16410.ZFCModel.D.atom V 0 2).both (IU16410.ZFCModel.D.atPair V 3 0 1)))
    change ∀ i, V.mem i Y ↔ V.mem i T ∧ ∃ x, V.mem x X ∧ V.atPair K x i at ry
    obtain ⟨x,xx⟩ := ex
    have xd := sub _ xx
    obtain ⟨i,iy,least⟩ := wo.least Y (fun _ hy => ((ry _).mp hy).1)
      ⟨_,(ry _).mpr ⟨(km.2 _ xd).1,x,xx,(km.2 _ xd).2⟩⟩
    obtain ⟨_,y,yx,yi⟩ := (ry _).mp iy
    refine ⟨y,yx,fun z zx => ?_⟩
    have yd := sub _ yx
    have zd := sub _ zx
    have iz := (ry _).mpr ⟨(km.2 _ zd).1,z,zx,(km.2 _ zd).2⟩
    have e := map_at km yi
    rcases least _ iz with eq|lt
    · exact .inl (ki _ _ yd zd (e.trans eq))
    · exact .inr ((rs _ _).mpr ⟨yd,zd,e.symm ▸ lt⟩)

end IU13B2.Dyadic.InternalTree.Loom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

def sharpPriorFirst (V : ZFCModel.{0}) (U R T x y : V.obj) : Prop :=
  (V.mem x U ∧ ¬ V.mem y U) ∨
  (V.mem x U ∧ V.mem y U ∧ V.atPair R x y) ∨
  (¬ V.mem x U ∧ ¬ V.mem y U ∧ V.atPair T x y)

theorem sharp_actual_prior_first_wellorder {U D R T : V.obj}
    (sub : V.sub U D) (r : SharpActualSetWellorder V U R) (t : SharpActualSetWellorder V D T) :
    ∃ S, SharpActualSetWellorder V D S ∧
      ∀ x y, V.atPair S x y ↔ V.mem x D ∧ V.mem y D ∧ sharpPriorFirst V U R T x y := by
  let ps := push U (push R (V.env T))
  obtain ⟨S,s⟩ := V.relate D D ps (fun w => sharpPriorFirst V (w 2) (w 3) (w 4) (w 0) (w 1))
    (by unfold sharpPriorFirst; int16410)
  change V.Rel D D S (sharpPriorFirst V U R T) at s
  have rs (x y : V.obj) : V.atPair S x y ↔ V.mem x D ∧ V.mem y D ∧ sharpPriorFirst V U R T x y :=
    ⟨fun h => by
      obtain ⟨a,b,ad,bd,eq⟩ := s.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨ad,bd,(s.2 _ _ ad bd).mp h⟩,
      fun ⟨xd,yd,h⟩ => (s.2 _ _ xd yd).mpr h⟩
  refine ⟨S,⟨?_,?_,?_,?_⟩,rs⟩
  · intro x xd h
    rcases ((rs _ _).mp h).2.2 with ⟨xu,xn⟩|⟨xu,_,e⟩|⟨_,_,e⟩
    · exact xn xu
    · exact r.irrefl _ xu e
    · exact t.irrefl _ xd e
  · intro x y z xd yd zd xy yz
    refine (rs _ _).mpr ⟨xd,zd,?_⟩
    obtain ⟨_,_,xy⟩ := (rs _ _).mp xy
    obtain ⟨_,_,yz⟩ := (rs _ _).mp yz
    rcases xy with ⟨xu,yn⟩|⟨xu,yu,e⟩|⟨xn,yn,e⟩ <;>
      rcases yz with ⟨yu,zn⟩|⟨yu,zu,f⟩|⟨yn,zn,f⟩
    · exact (yn yu).elim
    · exact (yn yu).elim
    · exact .inl ⟨xu,zn⟩
    · exact .inl ⟨xu,zn⟩
    · exact .inr (.inl ⟨xu,zu,r.trans _ _ _ xu yu zu e f⟩)
    · exact (yn yu).elim
    · exact (yn yu).elim
    · exact (yn yu).elim
    · exact .inr (.inr ⟨xn,zn,t.trans _ _ _ xd yd zd e f⟩)
  · intro x y xd yd
    by_cases xu : V.mem x U <;> by_cases yu : V.mem y U
    · rcases r.linear x y xu yu with e|e|e
      · exact .inl e
      · exact .inr (.inl ((rs _ _).mpr ⟨xd,yd,.inr (.inl ⟨xu,yu,e⟩)⟩))
      · exact .inr (.inr ((rs _ _).mpr ⟨yd,xd,.inr (.inl ⟨yu,xu,e⟩)⟩))
    · exact .inr (.inl ((rs _ _).mpr ⟨xd,yd,.inl ⟨xu,yu⟩⟩))
    · exact .inr (.inr ((rs _ _).mpr ⟨yd,xd,.inl ⟨yu,xu⟩⟩))
    · rcases t.linear x y xd yd with e|e|e
      · exact .inl e
      · exact .inr (.inl ((rs _ _).mpr ⟨xd,yd,.inr (.inr ⟨xu,yu,e⟩)⟩))
      · exact .inr (.inr ((rs _ _).mpr ⟨yd,xd,.inr (.inr ⟨yu,xu,e⟩)⟩))
  · intro X xd non
    by_cases someOld : ∃ x, V.mem x X ∧ V.mem x U
    · obtain ⟨Y,ry⟩ := V.cut U (V.env X) (fun s => V.mem (s 0) (s 1)) (IU16410.ZFCModel.D.atom V 0 1)
      change ∀ x, V.mem x Y ↔ V.mem x U ∧ V.mem x X at ry
      obtain ⟨a,ax,au⟩ := someOld
      obtain ⟨x,xy,min⟩ := r.least Y (fun _ h => ((ry _).mp h).1) ⟨a,(ry _).mpr ⟨au,ax⟩⟩
      obtain ⟨xu,xx⟩ := (ry _).mp xy
      refine ⟨x,xx,fun y yx => ?_⟩
      by_cases yu : V.mem y U
      · rcases min y ((ry _).mpr ⟨yu,yx⟩) with eq|e
        · exact .inl eq
        · exact .inr ((rs _ _).mpr ⟨sub _ xu,sub _ yu,.inr (.inl ⟨xu,yu,e⟩)⟩)
      · exact .inr ((rs _ _).mpr ⟨sub _ xu,xd _ yx,.inl ⟨xu,yu⟩⟩)
    · obtain ⟨x,xx,min⟩ := t.least X xd non
      refine ⟨x,xx,fun y yx => ?_⟩
      rcases min y yx with eq|e
      · exact .inl eq
      · exact .inr ((rs _ _).mpr ⟨xd _ xx,xd _ yx,
          .inr (.inr ⟨fun xu => someOld ⟨x,xx,xu⟩,fun yu => someOld ⟨y,yx,yu⟩,e⟩)⟩)

end IU13B2.Dyadic.InternalTree.Loom
