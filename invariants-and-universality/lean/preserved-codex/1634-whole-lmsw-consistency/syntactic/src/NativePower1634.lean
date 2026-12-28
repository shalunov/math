import NativeFoundation1634

/-! Bounded representations of subsets by names on one fixed ground
product, giving the full internal power set of a quotient object. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Native
open IU16410 (ZFCModel Formula push ordered_inj)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}

theorem bounded_formula (c : Coded V P) (g : Generic P G)
    (D : V.obj) (φ : Formula) (s : Nat → g.Domain)
    (bd : ∀ x, φ.holds g.mem (push x s) → ∃ t, V.mem t D ∧ g.name t = x) :
    ∃ b, ∀ x, g.mem x b ↔ φ.holds g.mem (push x s) := by
  obtain ⟨s,rfl⟩ := lift_params g s
  have d : Bin V (fun t p => Assert P (push t s) φ p) := by
    apply forcesDP c φ (C:=bindC (bindC (singleC V))) (s:=fun u => push u.1.2 s) (DF.here _)
    rintro (_|i)
    · exact (DF.here _).up
    · exact DF.const _ (s i)
  obtain ⟨T,h⟩ := name_with c g D d
  refine ⟨g.name T,fun x => ?_⟩
  rw [h]
  constructor
  · rintro ⟨t,_,rfl,p,hp,_,f⟩
    rw [← push_name]
    exact (g.truth _ _).mpr ⟨p,hp,f⟩
  · intro k
    obtain ⟨t,u,rfl⟩ := bd _ k
    rw [← push_name] at k
    obtain ⟨p,hp,f⟩ := (g.truth _ _).mp k
    exact ⟨t,u,rfl,p,hp,g.valid _ hp,f⟩

theorem pair_spec (c : Coded V P) (g : Generic P G) (a b : g.Domain) :
    ∃ z, ∀ x, g.mem x z ↔ x = a ∨ x = b := by
  obtain ⟨i,rfl⟩ := (readback g).2.1 a
  obtain ⟨j,rfl⟩ := (readback g).2.1 b
  obtain ⟨T,h⟩ := name_with c g (V.pair i j) (R:=fun t _ => t=t) (by slots1634)
  obtain ⟨p,hp⟩ := g.nonempty
  refine ⟨g.name T,fun x => ?_⟩
  rw [h]
  constructor
  · rintro ⟨u,k,rfl,_⟩
    rcases (V.laws.pair_spec _ _ _).mp k with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨i,(V.laws.pair_spec _ _ _).mpr (.inl rfl),rfl,p,hp,rfl⟩
    · exact ⟨j,(V.laws.pair_spec _ _ _).mpr (.inr rfl),rfl,p,hp,rfl⟩

def unionCode : Formula := .imp (.all (.imp (.mem 0 2) (.imp (.mem 1 0) .bot))) .bot

theorem union_iff (g : Generic P G) (x a : g.Domain) :
    unionCode.holds g.mem (push x (fun _ => a)) ↔ ∃ b, g.mem b a ∧ g.mem x b := by
  change (¬∀ b, g.mem b a → ¬ g.mem x b) ↔ _
  simp

theorem union_spec (c : Coded V P) (g : Generic P G) (a : g.Domain) :
    ∃ u, ∀ x, g.mem x u ↔ ∃ b, g.mem b a ∧ g.mem x b := by
  obtain ⟨a,rfl⟩ := (readback g).2.1 a
  obtain ⟨D,tr,m⟩ := IU16410.CohenRealization.ground_transitive_cover V a
  have bd (x) (h : unionCode.holds g.mem (push x (fun _ => g.name a))) :
      ∃ t, V.mem t D ∧ g.name t = x := by
    obtain ⟨b,w,k⟩ := (union_iff _ _ _).mp h
    obtain ⟨s,hs,rfl⟩ := child_names g tr m w
    exact child_names g tr hs k
  obtain ⟨u,h⟩ := bounded_formula c g D unionCode _ bd
  exact ⟨u,fun x => (h x).trans (union_iff _ _ _)⟩

theorem subsets_bounded (c : Coded V P) (g : Generic P G) (a : g.Domain) :
    ∃ W, ∀ x, (∀ y, g.mem y x → g.mem y a) → ∃ t, V.mem t W ∧ g.name t = x := by
  obtain ⟨a,rfl⟩ := (readback g).2.1 a
  obtain ⟨D,tr,m⟩ := IU16410.CohenRealization.ground_transitive_cover V a
  obtain ⟨A,L,j,l⟩ := c
  have c : Coded V P := ⟨A,L,j,l⟩
  obtain ⟨Z,z⟩ := V.cartesian D A
  refine ⟨V.power Z,?_⟩
  intro x sub
  obtain ⟨b,rfl⟩ := (readback g).2.1 x
  obtain ⟨T,h⟩ := V.defineRel D A (fun y q => InName P q y b)
    (inNameDP c (DF.here _) (DF.here _).up (DF.const _ b))
  refine ⟨T,(V.laws.power_spec _ _).mpr (fun t ht => (z _).mpr (h.1 t ht)),extensional c g _ _ ?_⟩
  intro u
  rw [g.members]
  constructor
  · rintro ⟨y,q,hq,e,rfl⟩
    obtain ⟨_,_,hy,_,eq⟩ := h.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact (show Member P G y b from ⟨q,hq,(h.2 _ _ hy ((j q).mpr (g.valid q hq))).mp e⟩)
  · intro e
    obtain ⟨y,hy,rfl⟩ := child_names g tr m (sub _ e)
    obtain ⟨q,hq,r⟩ := (show Member P G y b from e)
    exact ⟨y,q,hq,(h.2 _ _ hy ((j q).mpr (g.valid q hq))).mpr r,rfl⟩

def subCode : Formula := .all (.imp (.mem 0 1) (.mem 0 2))

theorem power_spec (c : Coded V P) (g : Generic P G) (a : g.Domain) :
    ∃ u, ∀ x, g.mem x u ↔ ∀ y, g.mem y x → g.mem y a := by
  obtain ⟨D,bd⟩ := subsets_bounded c g a
  exact bounded_formula c g D subCode (fun _ => a) bd

end IU1634.Native
