import NativeForces1634

/-! The full parameterized Separation and Replacement schemes on the
public all-name carrier. Witness bounds use the ground collection proof
and the actual forcing predicate for this order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
namespace IU1634.Native
open IU16410 (ZFCModel Formula push ordered_inj)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}

theorem lift_params (g : Generic P G) (s : Nat → g.Domain) :
    ∃ t : Nat → V.obj, g.name ∘ t = s :=
  ⟨fun i => ((readback g).2.1 (s i)).choose,
    funext fun i => ((readback g).2.1 (s i)).choose_spec⟩

theorem push_name (g : Generic P G) (x : V.obj) (s : Nat → V.obj) :
    g.name ∘ push x s = push (g.name x) (g.name ∘ s) := by
  funext i
  cases i <;> rfl

theorem name_with (c : Coded V P) (g : Generic P G) (A : V.obj)
    {R : V.obj → V.obj → Prop} (d : Bin V R) :
    ∃ T, ∀ z, g.mem z (g.name T) ↔ ∃ x, V.mem x A ∧ g.name x = z ∧ ∃ p ∈ G, R x p := by
  obtain ⟨B,_,b,_⟩ := c
  obtain ⟨T,r⟩ := pair_name A B d
  refine ⟨T,fun z => ?_⟩
  rw [g.members]
  constructor
  · rintro ⟨x,p,hp,h,e⟩
    obtain ⟨hx,_,u⟩ := (r _ _).mp h
    exact ⟨x,hx,e,p,hp,u⟩
  · rintro ⟨x,hx,e,p,hp,u⟩
    exact ⟨x,p,hp,(r _ _).mpr ⟨hx,(b _).mpr (g.valid p hp),u⟩,e⟩

theorem child_names (g : Generic P G) {D a : V.obj} (tr : V.isTrans D)
    (ha : V.mem a D) {x : g.Domain} (h : g.mem x (g.name a)) :
    ∃ t, V.mem t D ∧ g.name t = x := by
  obtain ⟨t,p,hp,i,rfl⟩ := (g.members _ _).mp h
  exact ⟨t,child tr ha (P:=P) (p:=p) ⟨_,self (g.valid _ hp),i⟩,rfl⟩

theorem separation (c : Coded V P) (g : Generic P G)
    (φ : Formula) (s : Nat → g.Domain) (a : g.Domain) :
    ∃ b, ∀ x, g.mem x b ↔ g.mem x a ∧ φ.holds g.mem (push x s) := by
  obtain ⟨t,rfl⟩ := lift_params g s
  obtain ⟨a,rfl⟩ := (readback g).2.1 a
  obtain ⟨D,tr,ha⟩ := IU16410.CohenRealization.ground_transitive_cover V a
  let R := fun x p => Entry P p x a ∧ Assert P (push x t) φ p
  have d : Bin V R := by
    apply DP.both (entryDP c (DF.here _) (DF.here _).up (DF.const _ a))
    apply forcesDP c φ (C:=bindC (bindC (singleC V))) (s:=fun u => push u.1.2 t) (DF.here _)
    rintro (_|i)
    · exact (DF.here _).up
    · exact DF.const _ (t i)
  obtain ⟨T,h⟩ := name_with c g D d
  refine ⟨g.name T,fun z => ?_⟩
  rw [h]
  constructor
  · rintro ⟨x,_,rfl,p,hp,⟨q,l,e⟩,_,k⟩
    exact ⟨(g.members _ _).mpr ⟨x,q,g.weaker p hp q l,e,rfl⟩,
      (push_name g x t) ▸ (g.truth (push x t) φ).mpr ⟨p,hp,k⟩⟩
  · rintro ⟨m,k⟩
    obtain ⟨x,p,hp,e,rfl⟩ := (g.members _ _).mp m
    rw [← push_name] at k
    obtain ⟨q,hq,l⟩ := (g.truth _ _).mp k
    obtain ⟨w,hw,i,j⟩ := g.directed p hp q hq
    have u : Entry P w x a := ⟨p,i,e⟩
    exact ⟨x,child tr ha u,rfl,w,hw,u,i.1,monotone _ _ _ l j⟩

def request (P : Poset V) (φ : Formula) (s : Nat → V.obj) (z y : V.obj) :=
  ∃ p x, z = V.ordered x p ∧ Assert P (push y (push x s)) φ p

theorem witness_bound (c : Coded V P) (φ : Formula) (s : Nat → V.obj) (D : V.obj) :
    ∃ W, ∀ x p, V.mem x D → P.valid p →
      (∃ y, Forces P (push y (push x s)) φ p) →
      ∃ y, V.mem y W ∧ Forces P (push y (push x s)) φ p := by
  obtain ⟨A,L,a,e⟩ := c
  have c : Coded V P := ⟨A,L,a,e⟩
  obtain ⟨Z,z⟩ := V.cartesian D A
  have d : Bin V (request P φ s) := by
    unfold request
    apply DP.some
    apply DP.some
    apply DP.both
    · slots1634
    apply forcesDP c φ (C:=bindC (bindC (bindC (bindC (singleC V)))))
      (s:=fun u => push u.1.1.2 (push u.2 s)) (DF.here _).up
    rintro (_|(_|i))
    · exact (DF.here _).up.up
    · exact DF.here _
    · exact DF.const _ (s i)
  obtain ⟨W,w⟩ := collect Z d
  refine ⟨W,?_⟩
  rintro x p hx hp ⟨y,h⟩
  obtain ⟨b,hb,_,_,q,_,r⟩ := w (V.ordered x p) ((z _).mpr ⟨x,p,hx,(a _).mpr hp,rfl⟩)
    ⟨y,p,x,rfl,hp,h⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) q
  exact ⟨b,hb,r⟩

theorem replacement (c : Coded V P) (g : Generic P G)
    (φ : Formula) (s : Nat → g.Domain) (a : g.Domain)
    (u : ∀ x, g.mem x a → ∃ y, φ.holds g.mem (push y (push x s)) ∧
      ∀ z, φ.holds g.mem (push z (push x s)) → z = y) :
    ∃ b, ∀ y, g.mem y b ↔ ∃ x, g.mem x a ∧ φ.holds g.mem (push y (push x s)) := by
  obtain ⟨t,rfl⟩ := lift_params g s
  obtain ⟨a,rfl⟩ := (readback g).2.1 a
  obtain ⟨D,tr,ha⟩ := IU16410.CohenRealization.ground_transitive_cover V a
  obtain ⟨W,w⟩ := witness_bound c φ t D
  let R := fun y p => ∃ x, Entry P p x a ∧ Assert P (push y (push x t)) φ p
  have d : Bin V R := by
    apply DP.some
    apply DP.both (entryDP c (DF.here _).up (DF.here _) (DF.const _ a))
    apply forcesDP c φ (C:=bindC (bindC (bindC (singleC V))))
      (s:=fun r => push r.1.1.2 (push r.2 t)) (DF.here _).up
    rintro (_|(_|i))
    · exact (DF.here _).up.up
    · exact DF.here _
    · exact DF.const _ (t i)
  obtain ⟨T,h⟩ := name_with c g W d
  refine ⟨g.name T,fun y => ?_⟩
  rw [h]
  constructor
  · rintro ⟨z,_,rfl,p,hp,x,⟨q,i,e⟩,_,k⟩
    refine ⟨g.name x,(g.members _ _).mpr ⟨x,q,g.weaker p hp q i,e,rfl⟩,?_⟩
    rw [← push_name,← push_name]
    exact (g.truth _ _).mpr ⟨p,hp,k⟩
  · rintro ⟨v,m,k⟩
    obtain ⟨x,p,hp,e,rfl⟩ := (g.members _ _).mp m
    obtain ⟨z,rfl⟩ := (readback g).2.1 y
    obtain ⟨_,_,unique⟩ := u _ m
    have old := unique _ k
    rw [← push_name,← push_name] at k
    obtain ⟨q,hq,l⟩ := (g.truth _ _).mp k
    obtain ⟨r,hr,i,j⟩ := g.directed p hp q hq
    have e' : Entry P r x a := ⟨p,i,e⟩
    obtain ⟨b,hb,f⟩ := w x r (child tr ha e') i.1 ⟨z,monotone _ _ _ l j⟩
    refine ⟨b,hb,Eq.trans (unique _ ?_) old.symm,r,hr,x,e',i.1,f⟩
    rw [← push_name,← push_name]
    exact (g.truth _ _).mpr ⟨r,hr,f⟩

end IU1634.Native
