import IU222LikelihoodGrowth
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}


def Part (P : Real M → Prop) (X Y : Real M → Real M) (r y : Real M) (m l : N M)
    (a b : N M) :=
  EventuallyAbove P X Y (digitTest X) (digitQuery m l 0 (digitWord m l 0 r))
    (Cyl r m) a b y

theorem part_test (X : Real M → Real M) (r s : Real M) (m l : N M) (e : Agree r (X s) m) :
    digitTest X (digitQuery m l 0 (digitWord m l 0 r)) s ↔ Agree r (X s) (plus m l) := by
  have g := digit_test_iff X r s m l 0 (by rw [base_zero,cylinder_agreement]; exact e)
  rwa [base_s,base_zero] at g

theorem congr_read {I J : N M → Real M → Prop} {w : N M}
    (e : ∀ t, InCyl (X t) w → (I i t ↔ J j t)) (s : Real M) :
    EventuallyAbove P X Y I i w a b s ↔ EventuallyAbove P X Y J j w a b s := by
  have z (v : N M) : (fun t => Cell P X Y w v t ∧ I i t) =
      (fun t => Cell P X Y w v t ∧ J j t) :=
    funext fun t => propext (and_congr_right (fun h => e t h.2.1))
  simp only [EventuallyAbove,forecast,z]

theorem start_part (P : Real M → Prop) (X Y : Real M → Real M) (r s : Real M) (l : N M) :
    Part P X Y r s 0 l = Prefix P X Y r s l := by
  have z : letters 0 l 0 r = r := by
    apply Real.by_bit; intro i; rw [letters_bit,site,base_zero,zp]
  have g : Cyl r 0 = Cyl (tag 0) 0 := cyl_eq (fun i e => (lt0 i e).elim)
  funext a b
  unfold Part Prefix digitWord; rw [z,g]

theorem parts_chain (h : BayesOn P X Y Y (digitTest X) (digitTest X) s) (g : P s)
    (m l b : N M) :
    ProductBounds (Part P X Y (X s) (Y s) m l) (Part P X Y (X s) (Y s) (plus m l) b)
      (Part P X Y (X s) (Y s) m (plus l b)) := by
  let r := X s
  let D := fun a q => digitQuery a q 0 (digitWord a q 0 r)
  let u := Cyl r m
  let v := Cyl r (plus m l)
  have z (t) (e : InCyl (X t) u) :
      digitTest X (D m l) t ↔ InCyl (X t) v :=
    (part_test X r t m l (agreeCyl e)).trans (cylinder_agreement _ _ _).symm
  have a : Branch P X Y Y (digitTest X) (D m l) u v := by
    refine ⟨fun t y f => ⟨y.1,(z t y.2).mp f⟩,?_,fun _ _ _ _ _ _ => id⟩
    intro t w _ _ c y
    have e : InCyl (X w) u := (cylinder_agreement _ _ _).mpr ((agreeCyl c.2).mono (leP _ _))
    exact ⟨⟨c.1,e⟩,(z _ e).mpr c.2,y⟩
  have c := h _ (D (plus m l) b) _ _ a ⟨g,own _ _⟩ ((z s (own _ _)).mpr (own _ _))
  have H : Reading P X Y (BothTests (digitTest X) (digitTest X))
      (cp (D m l) (D (plus m l) b)) u s = Part P X Y r (Y s) m (plus l b) := by
    funext A B
    apply propext
    apply congr_read
    intro t e
    simp only [BothTests,lo_cp,hi_cp]
    rw [part_test X r t m (plus l b) (agreeCyl e),← add_assoc]
    constructor
    · rintro ⟨p,q⟩
      exact (part_test _ _ _ _ _ (agreeCyl ((z _ e).mp p))).mp q
    intro v
    have y := v.mono (leP _ _)
    exact ⟨(z _ e).mpr ((cylinder_agreement _ _ _).mpr y),(part_test _ _ _ _ _ y).mpr v⟩
  rw [H] at c
  exact c

end Likelihood
end IU222FO.Decode
