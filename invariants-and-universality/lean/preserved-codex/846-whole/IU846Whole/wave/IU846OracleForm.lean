import IU846Category
import IU822RealizeDegree
import IU822Prec

/-! Formula transport in the fixed membership reduct. Preserve every
parameter when using the existing graph constructors in internal separation. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.Oracle
open IU842 (D Coord)
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {α : Type}

omit [Language.graph.Structure M] in
theorem slot {x : (α → M) → M} (hx : Coord x) (n : ℕ) (j : Fin n) (q : M) :
    ∃ i : α ⊕ Fin n, ∃ a : M, ∀ (v : α → M) (p : Fin n → M),
      p j = a → x v = Sum.elim v p i := by
  cases hx with
  | arg i => exact ⟨.inl i,q,fun _ _ _ => rfl⟩
  | par a => exact ⟨.inr j,a,fun _ _ e => e.symm⟩

variable [Nonempty M]

theorem formnat {x : (α → M) → M} (hx : Coord x) :
    D (fun v => nat (x v)) := by
  obtain ⟨ix,ax,ex⟩ := slot hx 1 0 (Classical.arbitrary M)
  let p : Fin 1 → M := ![ax]
  obtain ⟨φ,e⟩ := Code.dnat (M := M) ix
  refine ⟨1,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formpartialGraph {x : (α → M) → M} (hx : Coord x) :
    D (fun v => partialGraph (x v)) := by
  obtain ⟨ix,ax,ex⟩ := slot hx 1 0 (Classical.arbitrary M)
  let p : Fin 1 → M := ![ax]
  obtain ⟨φ,e⟩ := Code.dpartialGraph (M := M) ix
  refine ⟨1,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formpairCode {x y z : (α → M) → M} (hx : Coord x) (hy : Coord y) (hz : Coord z) :
    D (fun v => pairCode (x v) (y v) (z v)) := by
  obtain ⟨ix,ax,ex⟩ := slot hx 3 0 (Classical.arbitrary M)
  obtain ⟨iy,ay,ey⟩ := slot hy 3 1 (Classical.arbitrary M)
  obtain ⟨iz,az,ez⟩ := slot hz 3 2 (Classical.arbitrary M)
  let p : Fin 3 → M := ![ax,ay,az]
  obtain ⟨φ,e⟩ := Code.dpairCode (M := M) ix iy iz
  refine ⟨3,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl,ey v p rfl,ez v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formprecRun {x y z t : (α → M) → M} (hx : Coord x) (hy : Coord y) (hz : Coord z) (ht : Coord t) :
    D (fun v => precRun (x v) (y v) (z v) (t v)) := by
  obtain ⟨ix,ax,ex⟩ := slot hx 4 0 (Classical.arbitrary M)
  obtain ⟨iy,ay,ey⟩ := slot hy 4 1 (Classical.arbitrary M)
  obtain ⟨iz,az,ez⟩ := slot hz 4 2 (Classical.arbitrary M)
  obtain ⟨it,a_t,et⟩ := slot ht 4 3 (Classical.arbitrary M)
  let p : Fin 4 → M := ![ax,ay,az,a_t]
  obtain ⟨φ,e⟩ := Code.dprecRun (M := M) ix iy iz it
  refine ⟨4,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl,ey v p rfl,ez v p rfl,et v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formsearchRun {x y z : (α → M) → M} (hx : Coord x) (hy : Coord y) (hz : Coord z) :
    D (fun v => searchRun (x v) (y v) (z v)) := by
  obtain ⟨ix,ax,ex⟩ := slot hx 3 0 (Classical.arbitrary M)
  obtain ⟨iy,ay,ey⟩ := slot hy 3 1 (Classical.arbitrary M)
  obtain ⟨iz,az,ez⟩ := slot hz 3 2 (Classical.arbitrary M)
  let p : Fin 3 → M := ![ax,ay,az]
  obtain ⟨φ,e⟩ := Code.dsearchRun (M := M) ix iy iz
  refine ⟨3,p,φ,fun v => ?_⟩
  dsimp only
  rw [ex v p rfl,ey v p rfl,ez v p rfl]
  exact (e (Sum.elim v p)).symm

theorem formMem {x y : (α → M) → M} (hx : Coord x) (hy : Coord y) :
    D (fun v => mem (x v) (y v)) :=
  (IU842.D.mem hx hy).congr (fun _ => (memDef _ _).symm)

theorem formApp {x y z : (α → M) → M} (hx : Coord x) (hy : Coord y) (hz : Coord z) :
    D (fun v => app (x v) (y v) (z v)) := by
  have h : D (fun v => IU842.G (x v) (y v) (z v)) := by
    cases hx <;> cases hy <;> cases hz <;> fm
  exact h.congr (fun _ => (app822 _ _ _).symm)

macro "ofm" : tactic =>
  `(tactic| (first | unfold IU842.D₁ | unfold IU842.D₂ | skip
             repeat' first | apply IU842.Coord.arg | apply IU842.Coord.par | apply IU842.D.mem |
               apply formMem | apply IU842.D.eq | apply formnat | apply formApp |
               apply formpartialGraph | apply formpairCode | apply formprecRun | apply formsearchRun |
               apply IU842.D.and | apply IU842.D.or | apply IU842.D.iff | apply IU842.D.not |
               apply IU842.D.imp | apply IU842.D.all | apply IU842.D.ex | apply IU842.D.unique))

end IU846.Machine
