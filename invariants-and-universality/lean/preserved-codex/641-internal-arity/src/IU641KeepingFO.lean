import IU641Approx
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


variable {F P m k s x y : M.obj}

theorem Squares.retained (a : Squares M F P m k s) (hx : M.mem x (grid M))
    (hy : M.mem y (grid M)) (i : N M) (h : read M x i.v ≠ read M y i.v) :
    read M (read M F (diagonal M P x)) (val M s i).v ≠
      read M (read M F (diagonal M P y)) (val M s i).v := by
  obtain ⟨d,e⟩ := real_disagreement (((space_spec M _ _).mp hx).2 _)
    (((space_spec M _ _).mp hy).2 _) h
  let n := S (plus i d)
  exact a.split n i d (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _)) x y hx hy e _ _
    (diagonal_grid _ _ _) (diagonal_grid _ _ _) (a.cell hx n) (a.cell hy n)

theorem Squares.reflects (a : Squares M F P m k s) (hx : M.mem x (grid M))
    (hy : M.mem y (grid M))
    (e : E1 M (read M F (diagonal M P x)) (read M F (diagonal M P y))) : E1 M x y := by
  obtain ⟨n,t⟩ := e
  have large (i) : i ≤ val M s i := by
    apply D.ind (r:=fun i => i ≤ val M s i) _ (zle _) _ i
    · fo
    intro j l; exact Sle.mpr (llt l (a.inc _ _ (next _)))
  exact ⟨n,fun j h => Classical.byContradiction fun g =>
    a.retained hx hy j g (t _ (ll h (large j)))⟩

theorem Squares.after (a : Squares M F P m k s) (gf : GraphOn M F (grid M) (grid M))
    (cf : ContinuousOnGrid M F) (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    (i : N M) (e : ∀ r, i < r → read M x r.v = read M y r.v)
    (r : N M) (hr : val M s i < r) :
    read M (read M F (diagonal M P x)) r.v = read M (read M F (diagonal M P y)) r.v := by
  apply Classical.byContradiction
  intro ne
  have gx := diagonal_grid M P x
  have gy := diagonal_grid M P y
  obtain ⟨d,h⟩ := real_disagreement (((space_spec M _ _).mp (gf.2 _ gx)).2 _)
    (((space_spec M _ _).mp (gf.2 _ gy)).2 _) ne
  let w := S (plus r d)
  obtain ⟨u,c⟩ := cf _ gx w
  obtain ⟨v,b⟩ := cf _ gy w
  let n := S (plus i (plus u v))
  have l : i < n := ltS.mpr (leP _ _)
  have j : plus u v ≤ val M m n :=
    ll (le_of_lt (ltS.mpr (leQ _ _))) (a.width n)
  have atX := c _ (a.gridCenter n x hx)
    (fun t q ht hq => (a.cell hx n t q (tll ht (ll (leP _ _) j)) (tll hq (ll (leP _ _) j))).symm)
    r d (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
  have atY := b _ (a.gridCenter n y hy)
    (fun t q ht hq => (a.cell hy n t q (tll ht (ll (leQ _ _) j)) (tll hq (ll (leQ _ _) j))).symm)
    r d (ltS.mpr (leP _ _)) (ltS.mpr (leQ _ _))
  have tail := a.link n i l x y hx hy (fun t q ht _ _ => by unfold digit; rw [e t ht])
  have roweq := a.bound n i l x y hx hy tail r (Sle.mpr hr)
  unfold digit at atX atY
  rw [roweq] at atX
  exact h (atX.trans atY.symm)

/-- Genuine internal chart obtained by taking the diagonal of the
finite centers, then applying the original continuous map. -/
theorem keeping_of_squares (a : Squares M F P m k s) (gf : GraphOn M F (grid M) (grid M))
    (cf : ContinuousOnGrid M F) {B : M.obj}
    (target : ∀ x, M.mem x (grid M) → M.mem (cls1 M (read M F x)) B) :
    ∃ G, Chart M G s B ∧
      (∀ x, M.mem x (grid M) → read M G x = read M F (diagonal M P x)) ∧
      (∀ i : N M, ∀ x y, M.mem x (grid M) → M.mem y (grid M) → read M x i.v ≠ read M y i.v →
        read M (read M G x) (val M s i).v ≠ read M (read M G y) (val M s i).v) ∧
      (∀ x y, M.mem x (grid M) → M.mem y (grid M) →
        (E1 M (read M G x) (read M G y) ↔ E1 M x y)) := by
  obtain ⟨G,g,e⟩ := make_graph (X:=grid M) ((V.const F).rd (diagonalV P (V.root M)))
    (fun x _ => gf.2 _ (diagonal_grid M P x))
  have retained (i : N M) (x y) (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
      (h : read M x i.v ≠ read M y i.v) :
      read M (read M G x) (val M s i).v ≠ read M (read M G y) (val M s i).v := by
    rw [e _ hx,e _ hy]
    exact a.retained hx hy i h
  have red (x y) (hx : M.mem x (grid M)) (hy : M.mem y (grid M)) :
      E1 M (read M G x) (read M G y) ↔ E1 M x y := by
    rw [e _ hx,e _ hy]
    refine ⟨a.reflects hx hy,?_⟩
    rintro ⟨i,hi⟩
    exact ⟨S (val M s i),fun r hr => a.after gf cf hx hy i
      (fun j l => hi _ (le_of_lt l)) r (Sle.mp hr)⟩
  refine ⟨G,⟨g,?_,?_,a.inc,?_,fun x y hx hy i _ => retained i x y hx hy,
    fun x y hx hy => (red x y hx hy).mp⟩,e,retained,red⟩
  · intro x hx; rw [e _ hx]; exact target _ (diagonal_grid _ _ _)
  · intro x hx n
    obtain ⟨u,h⟩ := cf _ (diagonal_grid M P x) n
    refine ⟨u,?_⟩
    intro y hy q
    rw [e _ hx,e _ hy]
    exact h _ (diagonal_grid _ _ _) (a.continuous hx hy q)
  · intro x y hx hy i h r hr
    rw [e _ hx,e _ hy]
    exact a.after gf cf hx hy i h r hr

theorem x1_fusion (M : Model.{u}) :
    ∃ J, GraphOn M J (triples M (X1 M)) (X1 M) ∧
      ∀ B F P m k s, M.sub B (X1 M) → GraphOn M F (grid M) (grid M) →
        ContinuousOnGrid M F → (∀ x, M.mem x (grid M) → M.mem (cls1 M (read M F x)) B) →
        Squares M F P m k s → Colors M (X1 M) J B := by
  obtain ⟨J,g,r⟩ := x1_on_charts M
  refine ⟨_,g,?_⟩
  intro B F P m k s b h c t a
  obtain ⟨G,z,_⟩ := keeping_of_squares a h c t
  exact r _ G s b z

end IU641.FO
