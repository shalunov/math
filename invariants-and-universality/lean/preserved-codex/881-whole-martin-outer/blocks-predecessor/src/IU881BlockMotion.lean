import IU881ShearInverse
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

/-- An internal block automorphism, preserving the completed block
histories (not necessarily the intervening one-bit histories). -/
structure Motion (l : N M) (m : Nat) where
  pos : 0 < width M m
  go : Real M → Real M
  back : Real M → Real M
  undo : ∀ x, back (go x) = x
  redo : ∀ x, go (back x) = x
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {y : Γ → Real M}, RV A y → RV A (fun t => go (y t))
  revCode : ∀ {Γ : Type u} {A : Ctx M Γ} {y : Γ → Real M}, RV A y → RV A (fun t => back (y t))
  low : ∀ {i x z}, TapePrefix M (start l m i) x z → TapePrefix M (start l m i) (go x) (go z)
  revLow : ∀ {i x z}, TapePrefix M (start l m i) x z → TapePrefix M (start l m i) (back x) (back z)

variable (T₁ : Motion l m)

def Motion.inv : Motion l m :=
  ⟨T₁.pos,T₁.back,T₁.go,T₁.redo,T₁.undo,T₁.revCode,T₁.code,T₁.revLow,T₁.low⟩

theorem Motion.word (i : N M) (x z : Real M) :
    InCyl z (Cyl x (start l m i)) ↔ InCyl (T₁.go z) (Cyl (T₁.go x) (start l m i)) := by
  constructor
  · intro v
    apply (own _ _).transfer
    rw [Cyl,lo_tab]
    exact T₁.low (agreeCyl v)
  intro v
  have g := T₁.revLow (i:=i) (x:=T₁.go x) (z:=T₁.go z) (agreeCyl v)
  rw [T₁.undo,T₁.undo] at g
  exact (own _ _).transfer (by rw [Cyl,lo_tab]; exact g)

def signedShear (f : Lines l (width M m) a b) {t : N M} (v : t = 0 ∨ t = 1) : Motion l m :=
  ⟨f.pos,shear a b _ t,shear a b _ (toggleBit t),shear_inverse f v,
    fun x => by
      have h := shear_inverse f (toggle_valid t) x
      rwa [toggle_invol v] at h,
    shearV _ _ _ _,shearV _ _ _ _,shear_prefix f _,shear_prefix f _⟩

def translation (l a : N M) (s : 0 < width M m) (v : b = 0 ∨ b = 1) : Motion l m :=
  ⟨s,lineTranslate a _ b,lineTranslate a _ (toggleBit b),translate_inverse a s v,
    fun x => by
      have h := translate_inverse a s (toggle_valid b) x
      rwa [toggle_invol v] at h,
    translateV _ _ _,translateV _ _ _,translate_prefix a _ s,translate_prefix a _ s⟩

theorem Motion.continuous :
    ∃ g, IU882.Maps M (IU882.C M) (IU882.C M) g ∧
      (∀ E, ModelOpen M E → ModelOpen M (IU882.inv M (IU882.C M) g E)) ∧
      ∀ x : Real M, read M g x.v = (T₁.go x).v := by
  apply continuous_tape_graph (F:=T₁.go) (T₁.code (RV.view (V.root M)))
  intro n
  refine ⟨start l m n,fun x y h i u => T₁.low h i ?_⟩
  rcases start_grows l T₁.pos n with e|e
  · rwa [← e]
  exact trans u e

theorem Motion.cylinder {g : M.obj} (h : ∀ x : Real M, read M g x.v = (T₁.go x).v)
    (i : N M) (x : Real M) :
    IU882.inv M (IU882.C M) g (TapeCylinder M (start l m i) x) =
      TapeCylinder M (start l m i) (T₁.back x) := by
  apply M.ext
  intro z
  rw [IU882.inv_spec,tapeCylinder_spec (start l m i) (T₁.back x)]
  apply and_congr_right
  intro hz
  obtain ⟨y,rfl⟩ := (IU882.C_spec _).mp hz
  rw [h,tapeCylinder_spec,view_eq,view_eq,and_iff_right ((IU882.C_spec _).mpr ⟨_,rfl⟩)]
  constructor
  · intro u
    have e := T₁.revLow u
    rwa [T₁.undo] at e
  intro u
  have e := T₁.low u
  rwa [T₁.redo] at e

end IU881.Freeze.Block
