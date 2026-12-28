import RelayGraphTestWideNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def ImageSlice (V : ZFCModel.{0}) (j U D E : V.obj) :=
  ∀ t, V.mem t E ↔ V.mem t U ∧ V.mem t (V.app j D)

/-- The candidate least-Closed witness family is an actual subset
of the product of the two internal powersets. -/
theorem original_image_relation_family
    {X Y j C U : V.obj} (e : Elementary V X Y j) (tx : V.isTrans X)
    (pC : V.mem (V.power C) X) :
    ∃ H, ∀ D E, V.atPair H D E ↔ V.sub D C ∧ ImageSlice V j U D E := by
  obtain ⟨P,g⟩ := V.cartesian (V.power C) (V.power U)
  obtain ⟨H,h⟩ := V.cut P (push j (V.env U))
    (fun s => ∃ D E A, s 0 = V.ordered D E ∧ V.atPair (s 1) D A ∧
      ∀ t, V.mem t E ↔ V.mem t (s 2) ∧ V.mem t A) (by sets16410)
  refine ⟨H,?_⟩
  intro D E
  change V.mem (V.ordered D E) H ↔ _
  constructor
  · intro p
    obtain ⟨pP,L,R,A,de,la,eq⟩ := (h _).mp p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) de
    obtain ⟨L,R,lp,rp,co⟩ := (g _).mp pP
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) co
    rw [← map_at e.1 la] at eq
    exact ⟨(V.laws.power_spec _ _).mp lp,eq⟩
  · rintro ⟨dc,sl⟩
    have dp := (V.laws.power_spec _ _).mpr dc
    have ep := (V.laws.power_spec _ _).mpr (fun t ht => ((sl t).mp ht).1)
    have dx := tx _ pC _ dp
    exact (h _).mpr ⟨(g _).mpr ⟨D,E,dp,ep,rfl⟩,D,E,V.app j D,rfl,(e.1.2 _ dx).2,sl⟩

private def minusIn (V : ZFCModel.{0}) (X C D P : V.obj) :=
  ∀ s, V.mem s X → (V.mem s P ↔ V.mem s C ∧ ¬ V.mem s D)

private def meetIn (V : ZFCModel.{0}) (X C D P : V.obj) :=
  ∀ s, V.mem s X → (V.mem s P ↔ V.mem s C ∧ V.mem s D)

private theorem minusIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => minusIn V X (s 0) (s 1) (s 2)) := by
  refine ((Emb.member V 3 2).iff ((Emb.member V 3 0).and (Emb.member V 3 1).neg) |>.all 3).congr ?_
  intro X s
  simp (disch := decide) only [minusIn,Function.update_self,Function.update_of_ne]

private theorem meetIn_adm (V : ZFCModel.{0}) :
    Adm V (fun X s => meetIn V X (s 0) (s 1) (s 2)) := by
  refine ((Emb.member V 3 2).iff ((Emb.member V 3 0).and (Emb.member V 3 1)) |>.all 3).congr ?_
  intro X s
  simp (disch := decide) only [meetIn,Function.update_self,Function.update_of_ne]

theorem image_slice_minus
    {X Y j C U D E P Q : V.obj} (j₀ : Elementary V X Y j)
    (uY : V.sub U Y) (uC : V.sub U (V.app j C))
    (cX : V.mem C X) (dX : V.mem D X) (pX : V.mem P X)
    (sl : ImageSlice V j U D E) (old : minus V C D P) (new : minus V U E Q) :
    ImageSlice V j U P Q := by
  have orig : minusIn V X C D P := fun x _ => old _
  have img := (j₀.transfer3 (minusIn_adm V) cX dX pX).mp orig
  intro x
  rw [new]
  constructor
  · rintro ⟨xu,xe⟩
    refine ⟨xu,(img _ (uY _ xu)).mpr ⟨uC _ xu,?_⟩⟩
    exact fun xd => xe ((sl _).mpr ⟨xu,xd⟩)
  · rintro ⟨xu,xp⟩
    exact ⟨xu,fun xe => ((img _ (uY _ xu)).mp xp).2 ((sl _).mp xe).2⟩

theorem image_slice_meet
    {X Y j U D E P Q L R : V.obj} (j₀ : Elementary V X Y j)
    (uY : V.sub U Y) (dX : V.mem D X) (pX : V.mem P X) (lX : V.mem L X)
    (sl : ImageSlice V j U D E) (sk : ImageSlice V j U P Q)
    (old : meet V D P L) (new : meet V E Q R) :
    ImageSlice V j U L R := by
  have orig : meetIn V X D P L := fun x _ => old _
  have img := (j₀.transfer3 (meetIn_adm V) dX pX lX).mp orig
  intro x
  rw [new]
  constructor
  · rintro ⟨xe,xq⟩
    obtain ⟨xu,xd⟩ := (sl _).mp xe
    exact ⟨xu,(img _ (uY _ xu)).mpr ⟨xd,((sk _).mp xq).2⟩⟩
  · rintro ⟨xu,xr⟩
    obtain ⟨xd,xp⟩ := (img _ (uY _ xu)).mp xr
    exact ⟨(sl _).mpr ⟨xu,xd⟩,(sk _).mpr ⟨xu,xp⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
