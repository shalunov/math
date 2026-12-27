import IU611Generic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

theorem odD {E : Frame M α} {x w : α → M.obj} (hu : Var E w) (hx : Var E x) :
    Pure E (fun z => OD M (w z) (w z) (x z)) := by
  apply Pure.congr (P:=fun z => ∃ i, M.Ordinal i ∧ EvalOD M (w z) (w z) i (x z))
  · repeat' first | apply Pure.evalOD | pureStep
  exact fun _ => ordinalDecoding.symm

def MinimalBad (M : Sets.{u}) [ZF M] (u t a : M.obj) :=
  ∀ x, M.mem x a ↔ M.mem x t ∧ ¬ OD M u u x ∧ ∀ i, M.mem i x → OD M u u i

theorem minimalBadSet (ot : OD M u u t) (tr : M.isTrans t) (hx : M.mem x t)
    (nx : ¬ OD M u u x) : ∃ a, MinimalBad M u t a ∧ OD M u u a ∧ a ≠ M.empty := by
  obtain ⟨a,h⟩ := separate t
    (P:=fun x => ¬ OD M u u x ∧ ∀ i, M.mem i x → OD M u u i)
    (by unfold OD;repeat' first | apply D.relativeOD | foStep)
  refine ⟨a,h,?_,?_⟩
  · apply odFromTwo (leftOD u u) ot (P:=MinimalBad M)
    · intro α E X T A hu ht ha
      unfold MinimalBad
      repeat' first | apply odD | pureStep
    exact fun w => ⟨fun l => z.ext _ _ (fun i => (l i).trans (h i).symm),fun e => e.symm ▸ h⟩
  obtain ⟨y,hy,ny,k⟩ := minimal (P:=fun x => ¬ OD M u u x)
    (by apply D.unary;unfold OD;repeat' first | apply D.relativeOD | foStep) hx nx
  have e := (h _).mpr ⟨hy,ny,fun _ w => Classical.byContradiction (k _ (tr _ hy _ w) w)⟩
  exact fun l => z.empty_spec _ (l ▸ e)

def Conditions (M : Sets.{u}) [ZF M] (u a s : M.obj) :=
  ∀ p, M.mem p s ↔ M.sub p a ∧ p ≠ M.empty ∧ OD M u u p

theorem conditionsExist (u a : M.obj) : ∃ s, Conditions M u a s := by
  obtain ⟨s,k⟩ := separate (M.power a) (P:=fun p => p ≠ M.empty ∧ OD M u u p)
    (by unfold OD;repeat' first | apply D.relativeOD | foStep)
  exact ⟨_,fun p => (k _).trans (and_congr_left fun _ => z.power_spec ..)⟩

def Requirements (M : Sets.{u}) [ZF M] (u s b : M.obj) :=
  ∀ d, M.mem d b ↔ Dense M s d ∧ OD M u u d

theorem requirementsExist (u s : M.obj) : ∃ b, Requirements M u s b := by
  obtain ⟨b,k⟩ := separate (M.power s) (P:=fun d => Dense M s d ∧ OD M u u d)
    (by unfold Dense OD;repeat' first | apply D.relativeOD | foStep)
  exact ⟨_,fun d => (k _).trans (and_iff_right_of_imp (fun h => (z.power_spec ..).mpr h.1.1))⟩

theorem conditionsSmall (ad : AD M) (ha : M.AtMost a M.omega)
    (h : Conditions M u a s) : M.AtMost s M.omega :=
  smallFamily (u:=u) (v:=u) ad ha (fun _ e => ((h _).mp e).1) (fun _ e => ((h _).mp e).2.2)

theorem requirementsSmall (ad : AD M) (hs : M.AtMost s M.omega)
    (h : Requirements M u s b) : M.AtMost b M.omega :=
  smallFamily (u:=u) (v:=u) ad hs (fun _ e => ((h _).mp e).1.1) (fun _ e => ((h _).mp e).2)

theorem another (hx : M.mem x p) (op : OD M u u p) (nx : ¬ OD M u u x) :
    ∃ y, M.mem y p ∧ y ≠ x := by
  apply Classical.byContradiction
  intro ne
  apply nx
  apply odFrom op (P:=fun p y => M.mem y p)
  · intro α E P Y hp hy;exact Pure.mem hy hp
  exact fun y => ⟨fun hy => Classical.byContradiction fun e => ne ⟨_,hy,e⟩,fun e => e.symm ▸ hx⟩

theorem splitBad (h : MinimalBad M u t a) (kx : M.mem x a) (ky : M.mem y a)
    (ne : y ≠ x) : ∃ i, OD M u u i ∧ ¬ (M.mem i x ↔ M.mem i y) := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply z.ext
  intro i
  exact ⟨fun e => (Classical.byContradiction fun l => no ⟨_,((h _).mp ky).2.2 _ e,l⟩).mpr e,
    fun e => (Classical.byContradiction fun l => no ⟨_,((h _).mp kx).2.2 _ e,l⟩).mp e⟩

theorem avoidBad (h : MinimalBad M u t a) (k : Conditions M u a s) : Avoids M s a := by
  intro p x hp hx
  by_cases l : M.mem x p
  · obtain ⟨sub,_,op⟩ := (k _).mp hp
    obtain ⟨y,hy,ne⟩ := another l op ((h _).mp hx).2.1
    obtain ⟨i,oi,w⟩ := splitBad h hx (sub _ hy) ne
    obtain ⟨q,e⟩ := separate p (P:=fun b => (M.mem i b ↔ M.mem i y)) (by repeat' foStep)
    have b : M.sub q p := fun _ m => ((e _).mp m).1
    have yq := (e _).mpr ⟨hy,Iff.rfl⟩
    refine ⟨q,(k _).mpr ⟨fun _ m => sub _ (b _ m),fun t => z.empty_spec _ (t ▸ yq),?_⟩,
      b,fun m => w ((e _).mp m).2⟩
    by_cases m : M.mem i y
    · apply odFromTwo op oi (P:=fun p i q => ∀ x, M.mem x q ↔ M.mem x p ∧ M.mem i x)
      · intro α E P I Q vp vi vq;repeat' pureStep
      have eq (x) : M.mem x q ↔ M.mem x p ∧ M.mem i x := by rw [e];simp [m]
      exact fun r => ⟨fun l => z.ext _ _ (fun i => (l i).trans (eq i).symm),fun l => l.symm ▸ eq⟩
    apply odFromTwo op oi (P:=fun p i q => ∀ x, M.mem x q ↔ M.mem x p ∧ ¬ M.mem i x)
    · intro α E P I Q vp vi vq;repeat' pureStep
    have eq (x) : M.mem x q ↔ M.mem x p ∧ ¬ M.mem i x := by rw [e];simp [m]
    exact fun r => ⟨fun l => z.ext _ _ (fun i => (l i).trans (eq i).symm),fun l => l.symm ▸ eq⟩
  exact ⟨_,hp,fun _ e => e,l⟩

end IU611.Hjorth
