import FirstJump.InternalSpec
import FirstJump.Prescribed.Native
import RR.ModelA43

/-! The model's native dense opens at a prescribed generic. The interval
theorem uses the project's degree-valued interface. A.4.3 supplies the
random witness on the same cone as the universal statement. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal (DegreeMap OnCone RandomBelow)
open FirstJump.Prescribed.Internal (StrictInterval DenseOpens OneGeneric Conclusion
  ConstantApprox Coincidence)

noncomputable section
namespace FirstJump.GenericBridge
universe u
variable {M : Model.{u}} {F : Real M → M.obj}

theorem section_seven (iv : FirstJump.Internal.ADInterval.{u})
    (ad : AD M) (dc : DC M) (hf : DegreeMap F) (h : StrictInterval F) :
    OnCone (fun b => ∀ y, F b = degree y →
      ∀ g, DenseOpens (jump y) g → OneGeneric b g ∧ Conclusion F b y g) :=
  Prescribed.Internal.section_seven iv ad dc hf h

theorem with_random (iv : FirstJump.Internal.ADInterval.{u})
    (ad : AD M) (dc : DC M) (hf : DegreeMap F) (h : StrictInterval F) :
    OnCone (fun b => ∀ y, F b = degree y → ∀ g, DenseOpens (jump y) g →
      OneGeneric b g ∧ Conclusion F b y g ∧ RandomBelow F (join b g)) := by
  obtain ⟨c,k⟩ := Prescribed.Internal.with_random iv RR.Internal.ad ad dc hf h
  refine ⟨c,fun b l y hy g hg => ?_⟩
  have v := k b l y hy g (Prescribed.Internal.dense_input hg)
  exact ⟨Prescribed.Internal.genuine v.1.1,v⟩

/-- The literal constant approximation, with both boundedness and the
model's finite cardinality statement for its coincidence indices. -/
def Counted (b y g r : Real M) :=
  TLe r (join y g) ∧
  Computes (bit (join y g)) (fun i => bit ((fun _ : N M => r) (lo i)) (hi i)) ∧
  Bounded (Coincidence b (fun _ => r)) ∧
  Card (Coincidence b (fun _ => r)) (count (Coincidence b (fun _ => r)))

private theorem counted {b y g r : Real M}
    (h : TLe r (join y g) ∧ ConstantApprox b (join y g) r) : Counted b y g r := by
  obtain ⟨t,A,hA,u,v,w⟩ := h
  have e : A = fun _ => r := funext hA
  rw [e] at u v w
  exact ⟨t,u,v,w⟩

/-- Each representative at the extension supports every eligible random.
There is also one random working simultaneously for all representatives. -/
theorem prescribed (iv : FirstJump.Internal.ADInterval.{u})
    (ad : AD M) (dc : DC M) (hf : DegreeMap F) (h : StrictInterval F) :
    OnCone (fun b => ∀ y, F b = degree y → ∀ g, DenseOpens (jump y) g →
      OneGeneric b g ∧ TLe (jump (join b g)) (join (jump b) g) ∧
      TLe (join (jump b) g) (join y g) ∧
      (∀ v, F (join b g) = degree v → ∀ r, MartinLof (join b g) r →
        TLe r v → Counted b y g r) ∧
      ∃ r, MartinLof (join b g) r ∧ (∀ v, F (join b g) = degree v → TLe r v) ∧
        Counted b y g r) := by
  obtain ⟨c,k⟩ := with_random iv ad dc hf h
  refine ⟨c,fun b l y hy g hg => ?_⟩
  obtain ⟨one,⟨_,p,q,all⟩,u,r,e,t,m⟩ := k b l y hy g hg
  exact ⟨one,p,q,fun v hv z mz tz => counted (all z mz ⟨v,hv,tz⟩),
    r,m,fun v hv => t.trans ((degree_eq _ _).mp (e.symm.trans hv)).1,
    counted (all r m ⟨u,e,t⟩)⟩

end FirstJump.GenericBridge
