import IU222BranchReadings
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M} {I T : N M → Real M → Prop}

def Together (Y Z : Real M → Real M) (r : Real M) := join (Y r) (Z r)

def JointView (P : Real M → Prop) (Y Z W : Real M → Real M) :=
  ∀ r s, P r → P s → (W r = W s ↔ Y r = Y s ∧ Z r = Z s)

theorem joint_view (P : Real M → Prop) (Y Z : Real M → Real M) :
    JointView P Y Z (Together Y Z) :=
  fun _ _ _ _ => ⟨join_inj,fun h => by rw [Together,Together,h.1,h.2]⟩

theorem JointView.symm (v : JointView P Y Z W) : JointView P Z Y W :=
  fun r s p q => (v r s p q).trans and_comm

theorem index_branch (h : ChangeData P X Y Z) (v : JointView P Y Z W) (i w : N M) :
    Branch P X Y W (Indexed Y Z) i w w := by
  refine ⟨fun _ s _ => s,?_,?_⟩
  · intro r s l e g m
    obtain ⟨u,f⟩ := (v r s l.1 g.1).mp m
    exact ⟨g,((h.same l.1 g.1 u).mpr f).symm.trans e,u⟩
  intro r s l e g m eq
  exact (v r s l.1 g.1).mpr ⟨eq,(h.same l.1 g.1 eq).mp
    ((show readIndex Y Z r = i from e).trans (Eq.symm m))⟩

theorem digit_branch (P : Real M → Prop) (X Y : Real M → Real M) (b d j : N M)
    (s : Real M) :
    Branch P X Y Y (digitTest X) (digitQuery b d j (digitWord b d j s))
      (Cyl s (baseAt b d j)) (Cyl s (baseAt b d (S j))) := by
  simp only [Branch,digitTest,digitQuery,lo_cp,hi_cp]
  refine ⟨?_,?_,fun _ _ _ _ _ _ e => e⟩
  · intro r l e
    have v := (digit_eq (b:=b) (d:=d) (j:=j) (agreeCyl l.2)).mp (Eq.symm e)
    exact ⟨l.1,(own _ _).transfer (by rwa [Cyl,lo_tab])⟩
  intro r t _ _ u e
  have v := agreeCyl u.2
  have a := v.mono (base_mono b d (.inr (next j)))
  exact ⟨⟨u.1,(own _ _).transfer (by rwa [Cyl,lo_tab])⟩,((digit_eq a).mpr v).symm,e⟩

theorem joint_reading (P : Real M → Prop) (X Y : Real M → Real M)
    (I T : N M → Real M → Prop) (i j w : N M) (r : Real M) :
    Reading P X Y (BothTests I T) (cp i j) w r =
      Reading P X Y (BothTests T I) (cp j i) w r := by
  have h : BothTests I T (cp i j) = BothTests T I (cp j i) := by
    funext s; simp only [BothTests,lo_cp,hi_cp]; exact propext and_comm
  funext a b
  simp only [Reading,Prob,EventuallyAbove,h]

/-- Test identity q r_next = r q_refined. Each branch is parameterized
by an arbitrary extension s of the history, rather than by the sampled
child. Both products use exactly the same joint reading. -/
def Updates (P : Real M → Prop) (X Y Z W : Real M → Real M) (r : Real M) :=
  ∀ b d j i s, P r → readIndex Y Z r = i → Agree s (X r) (baseAt b d j) →
    let w := Cyl s (baseAt b d j)
    let v := Cyl s (baseAt b d (S j))
    let u := digitQuery b d j (digitWord b d j s)
    let q := Reading P X Y (digitTest X) u w r
    let old := Reading P X Y (Indexed Y Z) i w r
    let new := Reading P X Y (Indexed Y Z) i v r
    let refined := Reading P X W (digitTest X) u w r
    let joint := Reading P X Y (BothTests (Indexed Y Z) (digitTest X)) (cp i u) w r
    ProductBounds q new joint ∧ ProductBounds old refined joint

theorem updates_ae (ad : AD M) (h : ChangeData P X Y Z)
    (g : SignalD M W) (k : JointView P Y Z W) : AE M (Updates P X Y Z W) := by
  apply ((every_child ad h.domain h.input h.left (digitTests h.input) (indexTests h)).both
    (conditional_bayes ad h.domain h.input h.left g (indexTests h) (digitTests h.input))).imp
  intro r a b d j i s p t u w v z q old new refined joint
  have l : History P X w r := ⟨p,(own _ _).transfer (by rw [Cyl,lo_tab]; exact u)⟩
  have m := a.1 z i w v (digit_branch P X Y b d j s) l
  rw [joint_reading] at m
  exact ⟨m,a.2 i z w w (index_branch h k i w) l t⟩

end IU222FO.Decode
