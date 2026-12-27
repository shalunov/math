import G8111Projection

/-! The two internal strategy maps lift each responding play. Payoffs are separate from cover data. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


def chooseSide (M : Model.{u}) (r : Prop) (L D : M.obj) := if r then L else D

structure Cover (T U : Tree M) where
  node : M.obj
  first : M.obj
  second : M.obj
  projection : Projection T U node
  levels : ∀ r, Levels T U r (chooseSide M r first second)
  lift : ∀ (r : Prop) s, Strategy T r s → ∀ q, Path U q →
    Follows M r (whole T U r (chooseSide M r first second) s) q →
    ∃ p, Path T p ∧ Follows M r s p ∧ project M node p = q

def Cover.table (c : Cover T U) (r : Prop) := chooseSide M r c.first c.second
def Cover.forward (c : Cover T U) (r : Prop) (s : M.obj) :=
  whole T U r (c.table r) s

theorem Cover.legal (c : Cover T U) (a : Strategy T r s) :
    Strategy U r (c.forward r s) := (c.levels r).whole_legal a

theorem Cover.finite (c : Cover T U) (a : Strategy T r s) (n : N M) :
    trim U r (c.forward r s) n = send (c.table r) n (trim T r s n) :=
  (c.levels r).readback a n

theorem id_table (T : Tree M) (r : Prop) :
    chooseSide M r (identityLevels T True) (identityLevels T False) = identityLevels T r := by
  by_cases w : r
  · rw [propext (iff_true_intro w),chooseSide,ite_true]
  rw [propext (iff_false_intro w),chooseSide,ite_false]

def identity (T : Tree M) : Cover T T where
  node := unity M T.nodes
  first := identityLevels T True
  second := identityLevels T False
  projection := identity_projection T
  levels := fun r => by rw [id_table]; exact identity_levels _ _
  lift := by
    intro r s a p v w
    rw [id_table,identity_whole a] at w
    exact ⟨_,v,w,identity_path v⟩

theorem identity_forward (a : Strategy T r s) : (identity T).forward r s = s := by
  change whole T T r (chooseSide M r (identityLevels T True) (identityLevels T False)) s = s
  rw [id_table,identity_whole a]

theorem comp_table (c : Cover T U) (d : Cover U R) (r : Prop) :
    chooseSide M r (compositeLevels T True c.first d.first)
      (compositeLevels T False c.second d.second) =
      compositeLevels T r (c.table r) (d.table r) := by
  unfold Cover.table chooseSide
  by_cases w : r
  · simp only [propext (iff_true_intro w),ite_true]
  simp only [propext (iff_false_intro w),ite_false]

def Cover.comp (c : Cover T U) (d : Cover U R) : Cover T R where
  node := chain M T.nodes c.node d.node
  first := compositeLevels T True c.first d.first
  second := compositeLevels T False c.second d.second
  projection := c.projection.comp d.projection
  levels := fun r => by rw [comp_table]; exact (c.levels r).comp (d.levels r)
  lift := by
    intro r s a p v w
    rw [comp_table] at w
    have l : Levels T U r (c.table r) := c.levels r
    have j : Levels U R r (d.table r) := d.levels r
    rw [l.comp_whole j a] at w
    obtain ⟨q,y,b,f⟩ := d.lift r _ (c.legal a) p v w
    obtain ⟨z,x,h,g⟩ := c.lift r s a q y b
    refine ⟨_,x,h,?_⟩
    rw [c.projection.comp_path d.projection x,g,f]

theorem Cover.comp_send (c : Cover T U) (d : Cover U R) (v : Legal T r n.v s) :
    send ((c.comp d).table r) n s = send (d.table r) n (send (c.table r) n s) := by
  have h : (c.comp d).table r = compositeLevels T r (c.table r) (d.table r) := comp_table _ _ _
  rw [h,composite_send _ _ v]

theorem Cover.comp_forward (c : Cover T U) (d : Cover U R) (a : Strategy T r s) :
    (c.comp d).forward r s = d.forward r (c.forward r s) := by
  have h : (c.comp d).table r = compositeLevels T r (c.table r) (d.table r) := comp_table _ _ _
  unfold Cover.forward
  rw [h]
  exact (c.levels r).comp_whole (d.levels r) a

def preimage (c : Cover T U) (Y : M.obj) :=
  Chart.part M (paths T) (fun p => M.mem (project M c.node p) Y)

def complement (T : Tree M) (X : M.obj) :=
  Chart.part M (paths T) (fun p => ¬ M.mem p X)

theorem preimage_iff (c : Cover T U) (Y p : M.obj) :
    M.mem p (preimage c Y) ↔ Path T p ∧ M.mem (project M c.node p) Y := by
  rw [preimage,Chart.part_spec ((projectD c.node (V.root M)).mem (V.const Y)),paths_iff]

theorem complement_iff (T : Tree M) (X p : M.obj) :
    M.mem p (complement T X) ↔ Path T p ∧ ¬ M.mem p X := by
  rw [complement,Chart.part_spec ((V.root M).mem (V.const X)).neg,paths_iff]

def Matched (c : Cover T U) (X Y : M.obj) :=
  ∀ p, Path T p → (M.mem p X ↔ M.mem (project M c.node p) Y)

theorem preimage_matched (c : Cover T U) (Y : M.obj) : Matched c (preimage c Y) Y :=
  fun p v => (preimage_iff c Y p).trans (and_iff_right v)

theorem matched_complement {c : Cover T U} (a : Matched c X Y) :
    Matched c (complement T X) (complement U Y) := by
  intro p v
  rw [complement_iff,complement_iff,and_iff_right v,and_iff_right (c.projection.path v),a _ v]

theorem matched_comp {c : Cover T U} {d : Cover U R} (a : Matched c X Y)
    (b : Matched d Y Z) : Matched (c.comp d) X Z := by
  intro p v
  change M.mem p X ↔ M.mem (project M (chain M T.nodes c.node d.node) p) Z
  rw [a _ v,b _ (c.projection.path v),c.projection.comp_path d.projection v]

def Winning (T : Tree M) (X : M.obj) (r : Prop) (s : M.obj) :=
  Strategy T r s ∧ ∀ p, Path T p → Follows M r s p → (M.mem p X ↔ r)

def HasWin (T : Tree M) (X : M.obj) (r : Prop) := ∃ s, Winning T X r s

theorem descend {c : Cover T U} (a : Matched c X Y) (w : Winning T X r s) :
    Winning U Y r (c.forward r s) := by
  refine ⟨c.legal w.1,fun q v h => ?_⟩
  obtain ⟨p,u,b,rfl⟩ := c.lift r _ w.1 _ v h
  exact (a p u).symm.trans (w.2 p u b)

theorem descend_preimage (c : Cover T U) (w : HasWin T (preimage c Y) r) : HasWin U Y r :=
  let ⟨_,v⟩ := w
  ⟨_,descend (preimage_matched c Y) v⟩

end IU8111DC.TreeGame
