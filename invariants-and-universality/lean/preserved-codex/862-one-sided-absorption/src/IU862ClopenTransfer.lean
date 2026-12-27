import IU862CommuteSwap

/-! Extension of the clopen swap identity by induction on the remaining
internal length of a cylinder partition. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4400000
set_option maxRecDepth 5600

theorem swap_transfer_rv {x : Γ → Real M} (dx : RV A x) :
    RV A (fun t => SwapTape (x t)) :=
  (fnHeadTailInterleave (IU881.rowV dx (Num.const 1))
    (fnHeadTailInterleave (IU881.rowV dx (Num.const 0))
      (rvTailTape (rvTailTape dx))).tape).tape

private theorem clopen_meet_transfer {E F : M.obj} (e : InternallyClopen M E)
    (f : InternallyClopen M F) : InternallyClopen M (TapeMeet M E F) := by
  obtain ⟨e,i,ie⟩ := e
  obtain ⟨_,j,jf⟩ := f
  refine ⟨fun x h => e _ ((tapeMeet_spec _ _ _).mp h).1,plus i j,?_⟩
  intro x y l
  rw [tapeMeet_spec,tapeMeet_spec,tapeLocal_mono ie (leP i j) x y l,
    tapeLocal_mono jf (leQ i j) x y l]

private theorem prefix_reverse_transfer (n : N M) (x y : Real M) :
    TapePrefix M n x y ↔ TapePrefix M n y x :=
  ⟨fun h i t => (h i t).symm, fun h i t => (h i t).symm⟩

private theorem in_child_transfer (E : M.obj) (n : N M) (x : Real M) (b : N M) (y : M.obj) :
    M.mem y (TapeMeet M E (TapeCylinder M (S n) (ChildTape M x n b))) ↔
      M.mem y (TapeMeet M E (TapeCylinder M n x)) ∧ bit (view M y) n = IU823FO.bool b := by
  rw [tapeMeet_spec,tapeMeet_spec,tapeCylinder_spec,tapeCylinder_spec,
    prefix_reverse_transfer (S n),tape_prefix_to_child,prefix_reverse_transfer n x]
  simp only [and_assoc]

theorem partition_cylinder_meet (E : M.obj) (n : N M) (x : Real M) :
    Partition2 M (TapeMeet M E (TapeCylinder M n x))
      (TapeMeet M E (TapeCylinder M (S n) (ChildTape M x n 0)))
      (TapeMeet M E (TapeCylinder M (S n) (ChildTape M x n 1))) := by
  have z : IU823FO.bool (0 : N M) = 0 := by rw [IU823FO.bool,ite_eq_left rfl]
  have o : IU823FO.bool (1 : N M) = 1 := by rw [IU823FO.bool,ite_eq_right nz]
  constructor
  · intro y
    rw [in_child_transfer,in_child_transfer,z,o,← and_or_left]
    exact (and_iff_left (two_bits (view M y) n)).symm
  · intro y h
    rw [in_child_transfer,in_child_transfer,z,o] at h
    exact nz (h.2.2.symm.trans h.1.2)

def SwapMassImage (M : Model.{u}) (laws laws' E : M.obj) :=
  ∃ F, InternallyClopen M F ∧ (∀ x : Real M, M.mem x.v E ↔ M.mem (SwapTape x).v F) ∧
    IU823FO.read M (ProductClopen M laws) E = IU823FO.read M (ProductClopen M laws') F

theorem dSwapMassImage (laws laws' : M.obj) {E : Γ → M.obj} (d : V A E) :
    D A (fun t => SwapMassImage M laws laws' (E t)) := by
  unfold SwapMassImage
  apply D.ex
  apply D.and (dClopen (V.last _))
  apply D.and
  · apply D.allR
    let x := RV.view (V.last A.up)
    exact (x.v.mem d.up.up).iff ((swap_transfer_rv x).v.mem (V.last A).up)
  · exact ((V.const _).rd d.up).eq ((V.const _).rd (V.last _))

variable {laws laws' W W' : M.obj}

theorem swap_mass_partition (r : GenuineRepresentingRows M laws W)
    (s : GenuineRepresentingRows M laws' W') {E F G : M.obj}
    (p : Partition2 M E F G) (f : InternallyClopen M F) (g : InternallyClopen M G)
    (a : SwapMassImage M laws laws' F) (b : SwapMassImage M laws laws' G) :
    SwapMassImage M laws laws' E := by
  obtain ⟨H,h,j,u⟩ := a
  obtain ⟨K,k,l,v⟩ := b
  have t : Partition2 M (TapeUnion M H K) H K := by
    refine ⟨tapeUnion_spec _ _,?_⟩
    intro y hy
    obtain ⟨x,rfl⟩ := (C_spec _).mp (h.1 _ hy.1)
    apply p.2 (SwapTape x).v
    rw [j,l,swap_involution]
    exact hy
  refine ⟨_,tapeUnion_clopen h k,fun x => ?_,?_⟩
  · rw [p.1,j,l,tapeUnion_spec]
  · rw [(numeric_product_content (genuine_rows_projective r)).2.2.2 _ _ _ p f g,
      (numeric_product_content (genuine_rows_projective s)).2.2.2 _ _ _ t h k,u,v]

theorem swap_mass_meet (r : GenuineRepresentingRows M laws W)
    (s : GenuineRepresentingRows M laws' W')
    (c : ∀ (n : N M) (x : Real M), SwapMassImage M laws laws' (TapeCylinder M n x))
    {E : M.obj} (e : InternallyClopen M E) (m : N M) :
    ∀ k : N M, TapeLocal M E (plus k m) → ∀ x : Real M,
      SwapMassImage M laws laws' (TapeMeet M E (TapeCylinder M k x)) := by
  apply D.ind (r := fun m => ∀ k : N M, TapeLocal M E (plus k m) → ∀ x : Real M,
      SwapMassImage M laws laws' (TapeMeet M E (TapeCylinder M k x))) _ _ _ m
  · apply D.allN
    let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    apply D.imp (dTapeLocal (V.const E) (j.add i.up))
    apply D.allR
    exact dSwapMassImage _ _ (vTapeMeet (V.const E)
      (rvTapeCylinder j.up (RV.view (V.last _))))
  · intro k d x
    rw [p0] at d
    have eq (y : M.obj) (hy : M.mem y (TapeCylinder M k x)) : M.mem x.v E ↔ M.mem y E := by
      obtain ⟨cy,py⟩ := (tapeCylinder_spec _ _ _).mp hy
      obtain ⟨t,rfl⟩ := (C_spec _).mp cy
      rw [view_eq] at py
      exact d x t py
    by_cases h : M.mem x.v E
    · have a : TapeMeet M E (TapeCylinder M k x) = TapeCylinder M k x :=
        M.ext _ _ fun y => (tapeMeet_spec _ _ _).trans
          ⟨And.right,fun hy => ⟨(eq _ hy).mp h,hy⟩⟩
      rw [a]
      exact c _ _
    · have a : TapeMeet M E (TapeCylinder M k x) = M.empty :=
        M.ext _ _ fun y => (tapeMeet_spec _ _ _).trans
          (iff_of_false (fun hy => h ((eq _ hy.2).mpr hy.1)) (M.empty_spec _))
      rw [a]
      refine ⟨_,clopen_empty M,fun _ => iff_of_false (M.empty_spec _) (M.empty_spec _),?_⟩
      rw [(numeric_product_content (genuine_rows_projective r)).2.1,
        (numeric_product_content (genuine_rows_projective s)).2.1]
  · intro i ih k d x
    rw [ps,← sp] at d
    exact swap_mass_partition r s (partition_cylinder_meet E k x)
      (clopen_meet_transfer e (tapeCylinder_clopen _ _))
      (clopen_meet_transfer e (tapeCylinder_clopen _ _))
      (ih _ d _) (ih _ d _)

theorem swap_mass_image_of_cylinders (r : GenuineRepresentingRows M laws W)
    (s : GenuineRepresentingRows M laws' W')
    (c : ∀ (n : N M) (x : Real M), SwapMassImage M laws laws' (TapeCylinder M n x))
    {E : M.obj} (e : InternallyClopen M E) : SwapMassImage M laws laws' E := by
  obtain ⟨m,d⟩ := e.2
  have h := swap_mass_meet r s c e m 0 (by rwa [zp]) (blank M)
  have a : TapeMeet M E (TapeCylinder M 0 (blank M)) = E := by
    apply M.ext
    intro y
    rw [tapeMeet_spec,tapeCylinder_spec]
    exact ⟨And.left,fun hy => ⟨hy,e.1 y hy,fun i l => (lt0 i l).elim⟩⟩
  rwa [a] at h

/-- A mass-preserving swap on all actual cylinder generators respects
the product contents on arbitrary internal clopens. -/
theorem swap_clopen_mass_of_cylinders (r : GenuineRepresentingRows M laws W)
    (s : GenuineRepresentingRows M laws' W')
    (c : ∀ (n : N M) (x : Real M), ∃ E', InternallyClopen M E' ∧
      (∀ y : Real M, M.mem y.v (TapeCylinder M n x) ↔ M.mem (SwapTape y).v E') ∧
      IU823FO.read M (ProductClopen M laws) (TapeCylinder M n x) =
        IU823FO.read M (ProductClopen M laws') E') :
    SwapClopenMass M laws laws' := by
  intro E E' e e' h
  obtain ⟨F,f,j,a⟩ := swap_mass_image_of_cylinders r s c e
  have eq : F = E' := by
    apply M.ext
    intro y
    by_cases cy : M.mem y (C M)
    · obtain ⟨x,rfl⟩ := (C_spec _).mp cy
      have d := (j (SwapTape x)).symm.trans (h (SwapTape x))
      rwa [swap_involution] at d
    · exact iff_of_false (fun hy => cy (f.1 _ hy)) (fun hy => cy (e'.1 _ hy))
  rwa [eq] at a

end IU862.Native.Arithmetic
end
