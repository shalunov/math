import IU881StopIntegral

/-! Internal open covers in the observation filtration. Their infimum
is a cut in the same model. No completed measure on the range is used. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 5500
variable {G B μ E U L : M.obj} {p : Real M} {P : N M → Prop}
         {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj}

def atDepth (M : Model.{u}) (G B : M.obj) (t : M.obj) (n : N M) :=
  Cyl (observation M G B (view M t)) n

theorem depth_mem {t : M.obj} (h : M.mem t (IU882.C M)) (G B : M.obj) (n : N M) :
    M.mem t (observationCell M G B (atDepth M G B t n)) :=
  (observationCell_mem _ _ _ _).mpr ⟨h,own _ _⟩

def obsCover (M : Model.{u}) (G B E U : M.obj) :=
  M.mem U (ActualBorel M) ∧ M.sub E U ∧ ∀ t, M.mem t U →
    ∃ n, ∀ k, n ≤ k → M.sub (observationCell M G B (atDepth M G B t k)) U

theorem obsCoverD (G B E : M.obj) (a : V A f) : D A (fun t => obsCover M G B E (f t)) := by
  apply D.and (a.mem (V.const _))
  apply D.and (dsub (V.const E) a)
  apply D.all
  apply D.imp ((V.last A).mem a.up)
  apply D.exN
  apply D.allN
  have k := Num.norm (V.last A.up.up)
  have y := (observationV G B (RV.view (V.last A))).up.up
  exact ((Num.norm (V.last A.up)).up.le k).imp
    (dsub (observationCellV G B (cylD y k)) a.up.up.up)

theorem full_cover (G B : M.obj) (c : M.sub E (IU882.C M)) :
    obsCover M G B E (IU882.C M) :=
  ⟨(actualBorel_sigma M).2.1,c,fun _ _ => ⟨0,fun _ _ _ h => ((observationCell_mem _ _ _ _).mp h).1⟩⟩

def frequent (M : Model.{u}) (G B E : M.obj) (P : N M → Prop) :=
  ∀ t, M.mem t E → ∀ n, ∃ k, n ≤ k ∧ P (atDepth M G B t k)

def withinTest (M : Model.{u}) (G B U : M.obj) (P : N M → Prop) (w : N M) :=
  P w ∧ M.sub (observationCell M G B w) U

theorem withinD (G B U : M.obj) (d : LocalPred M P) :
    LocalPred M (withinTest M G B U P) :=
  fun a => (d a).and (dsub (observationCellV G B a) (V.const U))

theorem refine_cover (e : obstructs p G B) (c : obsCover M G B E U)
    (d : LocalPred M P) (s : frequent M G B E P) :
    obsCover M G B E (hitSet M G B (withinTest M G B U P)) ∧
      M.sub (hitSet M G B (withinTest M G B U P)) U := by
  have a := @hit_spec _ _ _ _ _ e (withinD G B U d)
  refine ⟨⟨hit_borel e (withinD G B U d),?_,?_⟩,?_⟩
  · intro t h
    have u := c.2.1 _ h
    obtain ⟨n,b⟩ := c.2.2 _ u
    obtain ⟨k,r,z⟩ := s _ h n
    exact (a t).mpr ⟨((actualBorel_spec _).mp c.1).1 _ u,k,z,b k r⟩
  · intro t h
    obtain ⟨_,n,b⟩ := (a t).mp h
    refine ⟨n,fun k nk x hx => ?_⟩
    obtain ⟨l,v⟩ := (observationCell_mem _ _ _ _).mp hx
    have r := cyl_eq ((agreeCyl v).mono nk)
    exact (a x).mpr ⟨l,n,by rwa [← r]⟩
  intro t h
  obtain ⟨u,n,b⟩ := (a t).mp h
  exact b.2 t (depth_mem u G B n)

def coverFloor (M : Model.{u}) (G B μ E : M.obj) :=
  M.sUnion (cut M (NumberCuts M) (fun r => ∀ U, obsCover M G B E U → M.sub r (read M μ U)))

theorem coverFloor_mem (G B μ E z : M.obj) :
    M.mem z (coverFloor M G B μ E) ↔ ∃ r, M.mem r (NumberCuts M) ∧
      (∀ U, obsCover M G B E U → M.sub r (read M μ U)) ∧ M.mem z r := by
  have d : D (base M) (fun r => ∀ U, obsCover M G B E U → M.sub r (read M μ U)) := by
    apply D.all
    have v := V.last (base M)
    exact (obsCoverD G B E v).imp (dsub (V.root M).up ((V.const μ).rd v))
  rw [coverFloor,M.union_spec]
  exact exists_congr fun _ => by rw [mem_cut _ d,and_assoc]

theorem floor_cut (M : Model.{u}) (G B μ E : M.obj) :
    M.mem (coverFloor M G B μ E) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  refine ⟨?_,?_,?_⟩
  · intro x a
    obtain ⟨r,b,_,t⟩ := (coverFloor_mem _ _ _ _ _).mp a
    exact ((numerical_cut_spec _).mp b).1 _ t
  · intro x y a b z
    obtain ⟨r,c,f,t⟩ := (coverFloor_mem _ _ _ _ _).mp b
    exact (coverFloor_mem _ _ _ _ _).mpr ⟨r,c,f,((numerical_cut_spec _).mp c).2.1 _ _ a t z⟩
  intro x a
  obtain ⟨r,b,f,t⟩ := (coverFloor_mem _ _ _ _ _).mp a
  obtain ⟨y,c,z⟩ := ((numerical_cut_spec _).mp b).2.2 _ t
  exact ⟨y,(coverFloor_mem _ _ _ _ _).mpr ⟨r,b,f,c⟩,z⟩

theorem floor_le (μ : M.obj) (c : obsCover M G B E U) :
    M.sub (coverFloor M G B μ E) (read M μ U) := by
  intro z h
  obtain ⟨_,_,b,t⟩ := (coverFloor_mem _ _ _ _ _).mp h
  exact b U c z t

theorem le_floor (a : M.mem L (NumberCuts M))
    (b : ∀ U, obsCover M G B E U → M.sub L (read M μ U)) :
    M.sub L (coverFloor M G B μ E) :=
  fun z h => (coverFloor_mem _ _ _ _ z).mpr ⟨_,a,b,h⟩

theorem floor_bounded (m : NativeFair M μ) (G B : M.obj) (c : M.sub E (IU882.C M)) :
    M.sub (coverFloor M G B μ E) (CutOne M) := by
  have y := floor_le μ (full_cover G B c)
  rwa [m.1.2.2.1] at y

theorem weighted_floor (m : NativeFair M μ) {Q : M.obj}
    (c : M.sub E (IU882.C M)) (a : M.mem L (NumberCuts M)) (q : M.mem Q (NumberCuts M))
    (u : M.sub Q (CutOne M)) (z : Q ≠ M.empty)
    (b : ∀ U, obsCover M G B E U → M.sub L (CutMul M Q (read M μ U))) :
    M.sub L (CutMul M Q (coverFloor M G B μ E)) := by
  have d := b _ (full_cover G B c)
  rw [m.1.2.2.1,cut_mul_one q] at d
  have v : unitPair M Q L := ⟨q,a,fun j i => (M.empty_spec j i).elim,d,u⟩
  have f : M.sub (ratio M Q L) (coverFloor M G B μ E) := by
    apply le_floor (ratio_cut _ _ _)
    intro U h
    apply mass_cancel q z u (ratio_cut _ _ _) (m.1.1.2 _ h.1) (probability_cut_bounded m.1 h.1)
    rw [ratio_exact v]
    exact b _ h
  have k := cut_left_scale_mono q (ratio_cut _ _ _) (floor_cut _ _ _ _ _) f
  rwa [ratio_exact v] at k

end IU881.Freeze
