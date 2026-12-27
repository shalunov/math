import IU881MotionSupport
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

variable (T₁ : Motion l m)

/-- The actual image of a block-boundary word. The pick has a unique
witness value at every valid boundary, independently of continuation. -/
def Motion.image (a : N M) :=
  pick 0 (fun b => ∃ x : Real M, InCyl x a ∧ b = Cyl (T₁.go x) (lo a))

theorem Motion.imageV (u : Num A i) : Num A (fun t => T₁.image (i t)) := by
  apply Num.pick
  apply D.exR
  have z := RV.view (V.last A.up)
  exact (inCylD z u.up.up).and ((Num.norm (V.last A)).up.eq (cylD (T₁.code z) u.up.up.lo))

theorem Motion.image_cyl (x : Real M) (i : N M) :
    T₁.image (Cyl x (start l m i)) = Cyl (T₁.go x) (start l m i) := by
  apply pick_spec
  · exact ⟨x,own _ _,by simp only [Cyl,lo_tab]⟩
  rintro _ ⟨z,p,rfl⟩
  have e := (canonical_word (n:=start l m i) ⟨T₁.go x,rfl⟩ _).mp ((T₁.word i x z).mp p)
  rw [show lo (Cyl x (start l m i)) = start l m i by rw [Cyl,lo_tab]]
  exact e.symm

theorem Motion.mapsLevel (h : Level (start l m k) a) : Level (start l m k) (T₁.image a) := by
  obtain ⟨x,rfl⟩ := h
  rw [T₁.image_cyl]
  exact ⟨_,rfl⟩

theorem Motion.mapsWord (h : Level (start l m k) a) : matched T₁ a (T₁.image a) := by
  obtain ⟨x,rfl⟩ := h
  rw [T₁.image_cyl]
  exact T₁.word _ _

theorem Motion.image_return (h : Level (start l m k) a) : T₁.inv.image (T₁.image a) = a := by
  obtain ⟨x,rfl⟩ := h
  rw [T₁.image_cyl,T₁.inv.image_cyl,show T₁.inv.go (T₁.go x) = x from T₁.undo x]

theorem at_next (h : Level (start l m k) a) (u : belowWord m a c) : Level (start l m (S k)) c := by
  rw [start_step]
  exact leaf_level h u

theorem Motion.mapsChild (h : Level (start l m k) a) (u : belowWord m a c) :
    belowWord m (T₁.image a) (T₁.image c) := by
  obtain ⟨x,rfl⟩ := at_next h u
  have p := leaf_sub h u x.v ((inputCell_spec _ _).mpr ⟨(M.power_spec _ _).mpr x.sub,
    by rw [view_eq]; exact own _ _⟩)
  rw [inputCell_spec,view_eq] at p
  have y := (T₁.mapsWord h x).mp p.2
  rw [T₁.image_cyl,start_step]
  exact real_leaf _ (T₁.mapsLevel h) _ y

theorem Motion.permutation (h : Level (start l m k) a) :
    (∀ c, belowWord m a c → belowWord m (T₁.image a) (T₁.image c) ∧ T₁.inv.image (T₁.image c) = c) ∧
    (∀ b, belowWord m (T₁.image a) b → belowWord m a (T₁.inv.image b) ∧ T₁.image (T₁.inv.image b) = b) := by
  refine ⟨fun _ v => ⟨T₁.mapsChild h v,T₁.image_return (at_next h v)⟩,fun b v => ?_⟩
  have y := T₁.inv.mapsChild (T₁.mapsLevel h) v
  rw [T₁.image_return h] at y
  exact ⟨y,T₁.inv.image_return (at_next (T₁.mapsLevel h) v)⟩

end IU881.Freeze.Block
