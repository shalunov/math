import IU1077ScanBoundary
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The second slice includes the common flag at the phase boundary. -/
def boundarySlice (a : D.Address) (k : Fin (D.scanTime (D.pair a) + 1)) : D.Occ :=
  (D.boundaryRun a ⟨D.wireLength a + k.val,by have := k.isLt; omega⟩).1

theorem boundarySlice_read (a : D.Address) :
    D.boundarySlice a = D.scanHistory (D.pair a) := by
  funext k
  exact congrArg Prod.fst (D.boundary_scan a k.val (Nat.le_of_lt_succ k.isLt))

theorem boundary_history (a : D.Address) :
    D.BlockHistory (D.pair a) (D.scanTime (D.pair a)) (D.boundarySlice a) := by
  rw [D.boundarySlice_read]
  exact D.scan_history _

theorem boundary_slice_at (a : D.Address) (k : ℕ) (hk : k ≤ D.scanTime (D.pair a)) :
    D.boundarySlice a ⟨k,by omega⟩ = D.scanAt (D.pair a) k :=
  (D.boundary_history a).read k hk

/-- Read both runs at their true positions within the combined history. -/
theorem boundary_stems (a : D.Address) (u : D.Face) (e : D.pair a = D.onRim u 2)
    (t : D.Along u) :
    let w := D.stemWidth u
    let h : D.scanTime (D.pair a) = 2*w+1 := by rw [e]; rfl
    let rear := D.boundarySlice a ⟨t.val+1,by have : t.val < w := t.isLt; omega⟩
    let front := D.boundarySlice a ⟨w+1+t.val,by have : t.val < w := t.isLt; omega⟩
    rear = D.rearPos u t.rev ∧ front = D.frontPos u t ∧
    rear.val = D.offset u.val + (w+3+t.val) ∧ front.val = D.offset u.val + t.val ∧
    ¬ D.FreeOcc rear ∧ ¬ D.FreeOcc front := by
  intro w h rear front
  have ht : t.val < w := t.isLt
  have rr : rear = D.scanAt (D.onRim u 2) (t.val+1) :=
    (D.boundary_slice_at a (t.val+1) (by omega)).trans (congrArg (fun d => D.scanAt d _) e)
  have ff : front = D.scanAt (D.onRim u 2) (w+1+t.val) :=
    (D.boundary_slice_at a (w+1+t.val) (by omega)).trans (congrArg (fun d => D.scanAt d _) e)
  have nr := (D.scan_early (D.pair a) (t.val+1) (by omega) (by omega)).2
  have nf := (D.scan_early (D.pair a) (w+1+t.val) (by omega) (by omega)).2
  rw [e] at nr nf
  rw [rr,ff]
  obtain ⟨⟨r₁,r₂⟩,⟨f₁,f₂⟩⟩ := D.wrap_order u t
  exact ⟨r₁,f₁,r₂,f₂,nr,nf⟩

/-- The zero of this block is still a local occurrence, even when
the width is zero and this is the destination rim slot. -/
theorem scan_local_zero (u : D.Face) :
    let i := D.scanAt (D.onRim u 2) (D.stemWidth u + 1)
    i = D.localOcc u 0 ∧ i.val = D.offset u.val ∧ D.normalBefore i ≠ D.rootTag := by
  have e : D.wrapSlot u (D.stemWidth u+1) (by omega) = 0 := by
    apply Fin.ext
    simp [wrapSlot]
  dsimp only
  rw [D.wrap_scan u _ (by omega),e,D.local_val]
  exact ⟨rfl,rfl,(D.normal_ends_ne_root _).1⟩

theorem boundary_tags (a : D.Address) :
    let j := D.boundaryRun a ⟨D.wireLength a,by omega⟩
    let z := D.boundaryRun a (Fin.last (D.wireLength a + D.scanTime (D.pair a)))
    D.normalAfter j.1 = D.normalBefore z.1 ∧
      ∀ k : D.BoundaryIndex a,
        D.normalBefore (D.boundaryRun a k).1 ≠ D.rootTag ∧
        D.normalAfter (D.boundaryRun a k).1 ≠ D.rootTag := by
  dsimp only
  rw [D.boundary_join,D.boundary_end,D.rho_apply]
  exact ⟨D.pre_sigma _,fun k => D.normal_ends_ne_root _⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
