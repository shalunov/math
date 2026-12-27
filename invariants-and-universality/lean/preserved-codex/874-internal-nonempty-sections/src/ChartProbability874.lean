import ChartBelow874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
open IU862.Native.Iteration.Raw
include z

theorem positive_below (f : NativeFair B μ)
    (p : IU.SmallTests.MapTo g B.omega (translatedFamily B)) (q : IU.SmallTests.Increasing g)
    (u : IU.SmallTests.SeqUnion T g B.omega) :
    IU.SmallTests.PositiveAt (coinGraph B μ) T x y ↔
    ∃ i t, IU.SmallTests.Get g i t ∧ IU.SmallTests.PositiveAt (coinGraph B μ) t x y := by
  obtain ⟨m,l⟩ := exact_below z f p q u
  have a := graph_iff.mp ((code_graph z).mpr ((sm_map z).mp p))
  have r (i : N B) : IU.SmallTests.Get g i.v (read B g i.v) :=
    sm_get.mpr ((a.1 _).mpr ⟨_,i.ok,rfl⟩)
  rw [sm_lift m,l,lift_union]
  constructor
  · rintro ⟨i,h⟩
    rw [values_read,lawLiftRows_read] at h
    exact ⟨_,_,r i,(sm_lift (p.range (r i))).mpr h⟩
  · rintro ⟨j,t,b,v⟩
    let i : N B := ⟨j,p.1.domain b⟩
    rw [p.single b (r i)] at v
    exact ⟨i,by rw [values_read,lawLiftRows_read]; exact (sm_lift (p.range (r i))).mp v⟩

theorem measure_graph (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ) :
    IU.SmallTests.Probability (coinGraph B μ) C B.omega := by
  have d : IU.SmallTests.Graph (coinGraph B μ) (translatedFamily B) :=
    ((sm_map z).mpr ((code_graph z).mp (graph_iff.mpr (lawLift_maps _ _)))).1
  obtain ⟨_,_,_,cuts⟩ := native_graph z f
  refine ⟨_,family_literal z hc,d,fun a r h => sm_unit z (cuts a r h),?_,?_,?_,?_⟩
  · intro e r t h
    obtain rfl := z.empty_ext t
    rw [(read_coin h).2,lawLift_pull_empty,f.1.2.1,liftCut_empty]
    exact B.empty_spec
  · intro i j m l
    obtain ⟨_,_,_,_,_,⟨A,v,o,b,t,h,p,s',r,_⟩,_⟩ := f.2.1
    have a : A = C := B.ext _ _ fun x => (t x).trans (codes_binary z hc)
    subst A
    obtain rfl := zero_iff.mp p
    obtain rfl := succ_iff.mp s'
    refine ⟨v,sm_app.mp h,sm_app.mp ((r.2.2 _ _ (code_rat.mpr m)).mpr ?_)⟩
    let i' : N B := ⟨i,m.1⟩
    let j' : N B := ⟨j,m.2.1⟩
    exact (cut_ratio i' j' 1 1).mpr (by
      rw [IU862.Native.Arithmetic.mul_one,IU862.Native.Arithmetic.one_mul]; exact l)
  · exact fun _ _ _ _ _ _ a b s t c => sm_coin_add z f a b s t c
  · exact fun _ _ _ _ a b s _ => positive_below z f a b s

theorem donor_regular (ad : IU874.AD B.toSets)
    (hc : maps B.toSets B.omega B.two C) (f : NativeFair B μ) :
    IU.SmallTests.Probability (coinGraph B μ) C B.omega ∧
    Fine (coinGraph B μ) C B.omega ∧ NoPointMass (coinGraph B μ) C C B.omega ∧
    ∀ D, B.sub D C → IU.SmallTests.Completed (coinGraph B μ) D C B.omega := by
  have h := measure_graph z hc f
  have fine := native_fine z hc f
  exact ⟨h,fine,fine_diffuse z hc h fine,fun _ u =>
    IU892Transfer.arbitrary_completed (sm_zf z) (sm_omega z) (sm_ad z ad) (sm_cantor z hc) h u⟩

#print axioms positive_below
#print axioms measure_graph
#print axioms donor_regular
end IU874.Link
