import IU881MotionPrograms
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

variable {r s v : N M}

theorem first_start (m : Nat) : start (0 : N M) m 0 = 0 := by rw [start,lineSlot,mul_zero,p0]

theorem first_next (m : Nat) : start (0 : N M) m (S 0) = width M m := by
  rw [start_step,first_start,zp]

theorem empty_start (m : Nat) : Level (start (0 : N M) m 0) (emptyWord M) := by
  rw [first_start]
  exact ⟨_,rfl⟩

theorem first_child (m : Nat) (v : N M) :
    belowWord m (emptyWord M) v ↔ Level (width M m) v := by
  have g : Level (0 : N M) (emptyWord M) := ⟨_,rfl⟩
  constructor
  · intro h
    have y := leaf_level g h
    rwa [zp] at y
  rintro ⟨x,rfl⟩
  have y := real_leaf m g x ((canonical_word g x).mpr (cyl_eq (fun j p => (lt0 j p).elim)))
  rwa [zp] at y

theorem Motion.empty (T₁ : Motion (0 : N M) m) : T₁.image (emptyWord M) = emptyWord M := by
  have e := T₁.mapsLevel (empty_start m)
  rw [first_start] at e
  obtain ⟨x,g⟩ := e
  exact g.trans (cyl_eq (fun i u => (lt0 i u).elim))

theorem first_symbol (m : Nat) (c i : N M) : symbol 0 m 0 c i = look c i := by
  rw [symbol,first_start,zp]

theorem tag_image (p : r < width M m) (q : s < width M m) (e : r ≠ s)
    (h : Level (width M m) v) :
    (signedShear (offsets 0 p q e) (.inl (rfl : (0 : N M) = 0))).image v =
      tagMap (width M m) r s v := by
  let T := signedShear (offsets 0 p q e) (.inl (rfl : (0 : N M) = 0))
  have y := (first_child m v).mpr h
  have g := T.mapsChild (empty_start m) y
  rw [T.empty] at g
  apply vector_eq ((first_child _ _).mp g) (tag_level _ _ _ _)
  intro i t
  have u : belowWord m (Cyl (zeroTape M) (start 0 m 0)) v := by rw [first_start]; exact y
  have a := shear_image p q e (.inl (rfl : (0 : N M) = 0)) _ u t
  rw [first_symbol,affine,carry_zero,show symbol (0 : N M) m 0 v = look v from
    funext (first_symbol m v)] at a
  rw [a,tag_read _ _ h t]
  split
  · rename_i z
    subst i
    rw [linear,ite_eq_left rfl,bxc,bx,ite_eq_left rfl,bx_normal]
  rfl

def starSum (m : Nat) (J : N M → M.obj) :=
  treeSum m (emptyWord M) (fun v => if star (width M m) v then J v else M.empty)

theorem star_typed {J : N M → M.obj} (h : ∀ v, star (width M m) v → M.mem (J v) (NumberCuts M)) :
    typedOn m (emptyWord M) (fun v => if star (width M m) v then J v else M.empty) := by
  intro v _
  change M.mem (if star (width M m) v then J v else M.empty) (NumberCuts M)
  split
  · exact h _ ‹_›
  exact numerical_zero M

theorem star_invariant (p : r < width M m) (q : s < width M m) (e : r ≠ s)
    {J : N M → M.obj} (h : ∀ v, star (width M m) v → M.mem (J v) (NumberCuts M)) :
    starSum m (fun v => J (tagMap (width M m) r s v)) = starSum m J := by
  let T := signedShear (offsets 0 p q e) (.inl (rfl : (0 : N M) = 0))
  have y := star_typed h
  have w := y
  rw [← T.empty] at w
  have z := T.sum (empty_start m) w
  rw [T.empty] at z
  refine Eq.trans ?_ z
  apply tree_congr
  intro i t
  have f := (first_child _ _).mp t
  have a : T.image i = tagMap (width M m) r s i := tag_image p q e f
  rw [a]
  by_cases u : star (width M m) i
  · rw [ite_eq_left u,ite_eq_left (tag_star p q e u)]
  have g : ¬ star (width M m) (tagMap (width M m) r s i) := by
    intro l
    have r := tag_star p q e l
    rw [tag_inverse p q e f] at r
    exact u r
  rw [ite_eq_right u,ite_eq_right g]

end IU881.Freeze.Block
