import PrefixRecursion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c i q d e r y z D V X H O I : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

def Prior (P : Plain M a b c) (H D i p : ZFSet.{u}) :=
  StageCode M P.locked.carrier c b a D H p ∧
    ∀ q ∈ M, ∀ d ∈ M, ∀ e ∈ M, ∀ r ∈ M, PartsG M p q d e r → Before M i r

include B in
theorem language_in {G S} (gm : G ∈ M) (sm : S ∈ M) (xm : X ∈ M) (vm : V ∈ M)
    (hm : H ∈ M) (P : Plain M a b c) :
    relation V X (fun D p => ∃ q ∈ P.locked.carrier, ∃ g ∈ G, ∃ r ∈ S,
      (∃ u ∈ M, p = pair q u ∧ u = pair g r) ∧ Legal M D H q g r) ∈ M := by
  have u := B.space
  have a := ((((two gm sm).cons P.locked.carrier_mem).cons hm).cons
    (B.transitive B.nat omega_zero))
  have w := (a.cons xm).cons vm
  apply relation_mem u vm xm a
  refine exMember u (parameter w 4).up.up (exMember u (parameter w 5).up.up.up
    (exMember u (parameter w 6).up.up.up.up (Test.and ?_ ?_)))
  · space_def u w
  exact legalTest u Slot.new.up.up.up.up (parameter w 3).up.up.up.up.up
    Slot.new.up.up Slot.new.up Slot.new

include B in
theorem language (bm : b ∈ M) (cm : c ∈ M) (am : a ∈ M) (k : RawSpace P X)
    (vm : V ∈ M) (hm : H ∈ M) :
    ∃ L ∈ M, ∀ D ∈ V, ∀ p, pair D p ∈ L ↔ StageCode M P.locked.carrier c b a D H p := by
  obtain ⟨G,gm,t⟩ := graphs B.space bm am
  obtain ⟨S,sm,w⟩ := supports B.space cm bm am (B.transitive B.nat omega_zero)
  refine ⟨_,language_in B gm sm k.mem vm hm P,?_⟩
  intro D n p
  constructor
  · intro a
    obtain ⟨_,_,q,j,g,v,r,t',⟨_,_,rfl,rfl⟩,l⟩ := rel_mem.mp a
    exact ⟨q,j,g,(t _).mp v,r,(w _).mp t',rfl,l⟩
  rintro ⟨q,j,_,⟨d,m,e,n',rfl,s⟩,r,h,rfl,f⟩
  exact rel_mem.mpr ⟨n,k.data j m n' h.1 s.1 s.edges_sub h.2.1,q,j,_,
    (t _).mpr ⟨d,m,e,n',rfl,s⟩,r,(w _).mpr h,⟨_,
    B.space.pairing (B.space.pairing m n') h.1,rfl,rfl⟩,f⟩


def EarlierData (M i p : ZFSet.{u}) :=
  ∀ q ∈ M, ∀ d ∈ M, ∀ e ∈ M, ∀ r ∈ M, PartsG M p q d e r → Before M i r

include B in
theorem prior_eq (k : PrefixEq i D O) (p : ZFSet.{u}) :
    Prior P H D i p ↔ p ∈ C.graph.carrier ∧ EarlierData M i p := by
  have same {q g r} (l : EarlierData M i (pair q (pair g r))) (qm : q ∈ M)
      (h : GraphCode M b a g) (rm : r ∈ M) :
      Legal M D H q g r ↔ Legal M O H q g r := by
    obtain ⟨d,u,e,v,rfl,h⟩ := h
    have p : Before M i r := l q qm d u e v r rm
      ⟨_,B.space.pairing (B.space.pairing u v) rm,_,B.space.pairing u v,rfl,rfl,rfl⟩
    have transfer (j) (jm : j ∈ M) (A) (am : A ∈ M) (w : pair j A ∈ r) :
        Allows M D H q (pair d e) r j A ↔ Allows M O H q (pair d e) r j A := by
      have t := k j (p j jm A am w) A
      constructor
      · rintro ⟨z,zm,c,x,xm,rfl,y,ym,rfl,f,h⟩
        exact ⟨z,zm,c,_,xm,rfl,_,ym,rfl,(t _ (pair_ne_null _ _)).mp f,h⟩
      rintro ⟨z,zm,c,x,xm,rfl,y,ym,rfl,f,h⟩
      exact ⟨z,zm,c,_,xm,rfl,_,ym,rfl,(t _ (pair_ne_null _ _)).mpr f,h⟩
    exact ⟨fun h j m A n w => (transfer j m A n w).mp (h j m A n w),
      fun h j m A n w => (transfer j m A n w).mpr (h j m A n w)⟩
  rw [C.stage.cond]
  constructor
  · rintro ⟨⟨q,u,g,h,r,s,rfl,f⟩,y⟩
    exact ⟨⟨_,u,_,h,_,s,rfl,(same y (P.locked.down P.locked.carrier_mem u) h s.1).mp f⟩,y⟩
  rintro ⟨⟨q,u,g,h,r,s,rfl,f⟩,y⟩
  exact ⟨⟨_,u,_,h,_,s,rfl,(same y (P.locked.down P.locked.carrier_mem u) h s.1).mpr f⟩,y⟩

end IU1634.Internal
