import IU1077ScanSlices
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Positive first return for blockNext itself, in every original block. -/
theorem block_first_return (a : D.Address) :
    0 < D.scanTime a ∧
    (D.blockNext ^ D.scanTime a) (D.site a) = D.site (D.sigma a) ∧
    D.FreeOcc ((D.blockNext ^ D.scanTime a) (D.site a)) ∧
    (∀ k : ℕ, 0 < k → k < D.scanTime a →
      D.StemOcc ((D.blockNext ^ k) (D.site a)) ∧ ¬ D.FreeOcc ((D.blockNext ^ k) (D.site a))) ∧
    (∀ k : ℕ, 0 < k → D.FreeOcc ((D.blockNext ^ k) (D.site a)) → D.scanTime a ≤ k) ∧
    (∃! m : ℕ, D.FirstBlockReturn a m) ∧
    (∀ b : D.Address, ∀ m : ℕ, D.FirstBlockReturn a m ∧ D.scanAt a m = D.site b ↔
      m = D.scanTime a ∧ b = D.sigma a) ∧
    (∀ b : D.Address, ∀ m : ℕ,
      (∃! q : Fin (m+1) → D.Occ, D.BlockHistory a m q ∧ q (Fin.last m) = D.site b) ↔
      m = D.scanTime a ∧ b = D.sigma a) := by
  have eq := (D.scan_power a (D.scanTime a)).trans (D.scan_finish a)
  refine ⟨D.scanTime_pos a,eq,?_,?_,?_,D.scan_first_unique a,D.scan_hit_iff a,D.scan_history_iff a⟩
  · rw [eq]
    exact D.site_free _
  · intro k hk lt
    rw [D.scan_power]
    exact D.scan_early a k hk lt
  intro k hk
  rw [D.scan_power]
  exact D.scan_minimal a k hk

theorem block_wrap_itinerary (u : D.Face) :
    let a := D.onRim u 2
    let w := D.stemWidth u
    D.scanTime a = 2*w+1 ∧ D.scanAt a (2*w+1) = D.site (D.onRim u 0) ∧
    (∀ k : ℕ, ∀ hk : k ≤ 2*w+1, D.scanAt a k = D.localOcc u (D.wrapSlot u k hk)) ∧
    (∀ k l : ℕ, k ≤ 2*w+1 → l ≤ 2*w+1 → (D.scanAt a k = D.scanAt a l ↔ k = l)) ∧
    (∀ k : ℕ, k ≤ 2*w+1 → (D.FreeOcc (D.scanAt a k) ↔ k = 0 ∨ k = 2*w+1)) ∧
    (∀ t : D.Along u,
      D.scanAt a (t.val+1) = D.rearPos u t.rev ∧
      D.scanAt a (w+1+t.val) = D.frontPos u t) ∧
    (∀ t : D.Along u,
      let rear := D.scanAt a (w-t.val)
      let front := D.scanAt a (w+1+t.val)
      rear ≠ front ∧ D.bankMate rear = some front ∧ D.bankMate front = some rear ∧
      ¬ D.FreeOcc rear ∧ ¬ D.FreeOcc front ∧
      D.port rear = mate (D.rearPort u t) ∧ D.port front = D.frontPort u t ∧
      D.reading rear = D.reverseArrow (D.reading front)) := by
  refine ⟨rfl,D.wrap_finish u,D.wrap_scan u,D.wrap_injective u,D.wrap_free_iff u,
    fun t => ⟨(D.wrap_order u t).1.1,(D.wrap_order u t).2.1⟩,?_⟩
  intro t
  obtain ⟨_,_,ne,mb,mf,_,nr,_,nf,ports⟩ := D.wrap_stem_read u t
  exact ⟨ne,mb,mf,nr,nf,ports⟩

/-- The wire phase and the scan phase are literal slices of a single
finite run. Only the two ends of the scan use the sigma cut equation. -/
theorem crossed_block_scan (a : D.Address) :
    let l := D.wireLength a
    let m := D.scanTime (D.pair a)
    let q := D.boundaryRun a
    q 0 = (D.site a,false) ∧
    q ⟨l,by omega⟩ = (D.site (D.pair a),true) ∧
    q (Fin.last (l+m)) = (D.site (D.rho a),false) ∧
    (∀ k : ℕ, ∀ hk : k ≤ l, q ⟨k,by omega⟩ = D.orientedWire a ⟨k,by omega⟩) ∧
    (∀ k : ℕ, ∀ hk : k < l, D.Crossed (q ⟨k,by omega⟩) (q ⟨k+1,by omega⟩)) ∧
    Relation.EqvGen D.Crossed (q 0) (q ⟨l,by omega⟩) ∧
    (∀ k : ℕ, ∀ hk : k ≤ m, q ⟨l+k,by omega⟩ = D.scanFlag (D.pair a) ⟨k,by omega⟩) ∧
    (∀ k : ℕ, ∀ hk : k < m,
      q ⟨l+(k+1),by omega⟩ = (D.blockNext (q ⟨l+k,by omega⟩).1,false)) ∧
    D.BlockHistory (D.pair a) m (D.boundarySlice a) ∧ D.FirstBlockReturn (D.pair a) m ∧
    D.normalAfter (q ⟨l,by omega⟩).1 = D.normalBefore (q (Fin.last (l+m))).1 ∧
    (∀ k : D.BoundaryIndex a, D.normalBefore (q k).1 ≠ D.rootTag ∧
      D.normalAfter (q k).1 ≠ D.rootTag) := by
  refine ⟨D.boundary_start a,D.boundary_join a,D.boundary_end a,D.boundary_wire a,
    D.boundary_crossing a,?_,D.boundary_scan a,D.boundary_advance a,D.boundary_history a,
    (D.boundary_history a).first,D.boundary_tags a⟩
  rw [D.boundary_start,D.boundary_join]
  exact (D.wire_before_after a).1

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
