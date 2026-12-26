import Traces1639

/-! Every word on a cyclic level with local central projection zero is a central pair. Its image is therefore forced by its first coordinate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}
variable {T : Canvas κ B C} {K : Fiber κ B} {hg : ClassTwo K.Point}
  {U : Projection T K.congruence hg} {a : SmallDivisible κ} {x y : K.Point}
variable {l : ℕ} {W : U.Basis n l} {j : Subgroup.center K.Point →* H}
  {f : W.S → H} {E F : Set W.S}
variable {z w : K.Point × H} {R : EqValue B H}

def trace (W : U.Basis n l) (j : Subgroup.center K.Point →* H) (f : W.S → H) (p : B) :=
  words (graphZ j) (letters W f) (activeAt W p)

theorem trace_down (he : q ≤ p) : trace W j f p ≤ trace W j f q :=
  word_mono fun _ hi => he.trans hi

theorem trace_of_center (x : Subgroup.center K.Point) :
    (x.val,j x) ∈ trace W j f p := word_z ⟨x,rfl⟩

theorem lift_span (W : U.Basis n l) (j : Subgroup.center K.Point →* H) (f : W.S → H)
    (h : a ∈ span W.S p) : ∃ z ∈ trace W j f p, U.value p z.1 a := by
  induction h using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b,hb,he⟩ := ha
    let i : W.S := ⟨(b,a),hb⟩
    exact ⟨letters W f i,word_g (i := i) he,(W.val i).mono he⟩
  | zero => exact ⟨1,(trace _ _ _ _).one_mem,U.center 1⟩
  | neg _ _ ih =>
    obtain ⟨z,hz,he⟩ := ih
    exact ⟨z⁻¹,(trace _ _ _ _).inv_mem hz,he.inv⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨z,hz,he⟩ := ih
    obtain ⟨w,hw,hd⟩ := jh
    exact ⟨z*w,(trace _ _ _ _).mul_mem hz hw,he.mul hd⟩

theorem hit (W : U.Basis n l) (j : Subgroup.center K.Point →* H) (f : W.S → H)
    (hx : U.value p x a) (ha : a ∈ level U.chart l.factorial p) :
    Dense p (fun r => ∃ z ∈ trace W j f r, r ≤ K.congruence.eq x z.1) := by
  intro q hq hqp
  obtain ⟨r,hr,hrq,hh⟩ := W.total q hq a (level_anti U.anti _ hqp ha)
  obtain ⟨z,hz,he⟩ := lift_span W j f hh
  have h := (hx.mono (hrq.trans hqp)).mul he.inv
  rw [add_neg_cancel] at h
  obtain ⟨w,hw⟩ := Projection.local_center h
  refine ⟨r,hr,hrq,(w.val,j w)*z,(trace _ _ _ _).mul_mem (trace_of_center w) hz,?_⟩
  have eq := mulEq hw (same K.congruence z.1)
  rwa [inv_mul_cancel_right] at eq

def Agrees (R : EqValue B H) (j : Subgroup.center K.Point →* H) : Prop :=
  ∀ a b, R.eq (j a) (j b) = K.congruence.eq a.val b.val

theorem trace_fun (h : Matches W j f) (ha : Agrees (K := K) R j)
    (hz : z ∈ trace W j f p) (hw : w ∈ trace W j f p)
    (he : p ≤ K.congruence.eq z.1 w.1) : p ≤ R.eq z.2 w.2 := by
  by_cases hp : p = ⊥
  · exact hp.le.trans bot_le
  have hz' : p ≤ K.congruence.eq (z*w⁻¹).1 1 := by
    simpa only [Prod.fst_mul,Prod.fst_inv,mul_inv_cancel] using
      mulEq he (same K.congruence w.1⁻¹)
  obtain ⟨a,ea⟩ := zero_word h (bot_lt_iff_ne_bot.mpr hp)
    ((trace W j f p).mul_mem hz ((trace W j f p).inv_mem hw)) ((U.center 1).change hz')
  have e : p ≤ R.eq (j a) (j 1) := by
    rw [ha]
    rw [← ea] at hz'
    exact hz'
  rw [map_one] at e
  have e' : j a = z.2*w.2⁻¹ := congrArg Prod.snd ea
  rw [e'] at e
  simpa only [inv_mul_cancel_right,one_mul] using mulEq e (same R w.2)

end IU1639.NamedGroup.Middle
