import FourCoordinates1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

/- Scope of the internal readings. The characterization on the
right of each biconditional is a remaining forcing problem. -/
variable {l a b c t O H r τ : ZFSet.{u}}

def DisplayLow (N a b c : ZFSet.{u}) :=
  Next N omega a ∧ Next N a b ∧ Next N b c ∧ PowerSize N omega b ∧ PowerSize N a c

def Remaining (P : InternalForcing M) (G : Set P.Conditions) (a b c : ZFSet.{u}) :=
  NoCollapse P G a ∧ NoCollapse P G b ∧ NoCollapse P G c ∧ RealIndex P G b ∧
    PowerSize (extension P G) a c

theorem display_iff (B : Ground M l) (v : Levels M l a b c t)
    {P : InternalForcing M} {G : Set P.Conditions} (g : Generic P G) {T}
    (bank : Bank (extension P G) b T) :
    DisplayLow (extension P G) a b c ↔ Remaining P G a b c :=
  and_congr (successor_iff B.axioms g v.first.2.1)
    (and_congr (successor_iff B.axioms g v.second.2.1)
      (and_congr (successor_iff B.axioms g v.third.2.1)
        (and_congr (bank_iff B.axioms g v.second.1 bank) Iff.rfl)))

theorem comparison_arithmetic (B : Ground M l) (v : Levels M l a b c t)
    (D : Plain M a b c) (C : Comparison D O H) (A : Continuation C τ r) :
    (∀ G, Generic D.full G → (DisplayLow (extension D.full G) a b c ↔ Remaining D.full G a b c)) ∧
    (∀ G, Generic C.full G → (DisplayLow (extension C.full G) a b c ↔ Remaining C.full G a b c)) ∧
    (∀ G, Generic A.full G → (DisplayLow (extension A.full G) a b c ↔ Remaining A.full G a b c)) :=
  ⟨fun _ g => display_iff B v g (D.bank g),fun _ g => display_iff B v g (C.bank g),
    fun _ g => display_iff B v g (A.reals.2.2.1 g)⟩

theorem first_faces (B : Ground M l) (v : Levels M l a b c t)
    (D : FirstStages M a c t) {G : Set D.full.Conditions} (g : Generic D.full G) :
    (∀ i : Fin 4, faceGraph c i ∈ M ∧ faceGraph c i ∈ extension D.full G ∧
      IsFunc (quads c) (triples c) (faceGraph c i)) ∧
    ∀ x ∈ c, ∀ y ∈ c, ∀ z ∈ c, ∀ w ∈ c,
      pair (quad x y z w) (tuple y z w) ∈ faceGraph c 0 ∧
      pair (quad x y z w) (tuple x z w) ∈ faceGraph c 1 ∧
      pair (quad x y z w) (tuple x y w) ∈ faceGraph c 2 ∧
      pair (quad x y z w) (tuple x y z) ∈ faceGraph c 3 := by
  refine ⟨fun i => ?_,fun _ hx _ hy _ hz _ hw => ⟨face_entry 0 hx hy hz hw,
    face_entry 1 hx hy hz hw,face_entry 2 hx hy hz hw,face_entry 3 hx hy hz hw⟩⟩
  have q := four_coordinates B.space v.third.1 i
  exact ⟨q.1,stock_in_extension D.full g B.axioms.basic q.1,q.2⟩


end IU1634.Internal
