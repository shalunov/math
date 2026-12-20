module
public import SKGridCells

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

variable {β : ℝ} {m : ℕ}

def along (β : ℝ) (i : Cell m) (t : ℝ) (f : ℝ → ℝ) :=
  (1-unitPos β i t)*f (lo β i) + unitPos β i t * f (hi β i)

def bilinear (β : ℝ) (i j : Cell m) (p : History n) (t v : ℝ) :=
  along β i t (fun a => along β j v (Q p a))

theorem along_lo (β : ℝ) (i : Cell m) (f : ℝ → ℝ) :
    along β i (lo β i) f = f (lo β i) := by simp [along,unitPos]

theorem along_hi (hb : 0 < β) (i : Cell m) (f : ℝ → ℝ) :
    along β i (hi β i) f = f (hi β i) := by
  have e : hi β i-lo β i = widthD β m := by unfold hi lo node;push_cast;ring
  simp [along,unitPos,e,(widthD_pos hb m).ne']

theorem along_match (hb : 0 < β) {i j : Cell m} {t : ℝ}
    (a : t ∈ box β i) (b : t ∈ box β j) (f : ℝ → ℝ) :
    along β i t f = along β j t f := by
  wlog h : i ≤ j generalizing i j
  · exact (this b a (le_of_not_ge h)).symm
  rcases h.eq_or_lt with rfl|e
  · rfl
  have g : hi β i ≤ lo β j := node_mono hb m (show i.val+1 ≤ j.val from e)
  have w := le_antisymm a.2 (g.trans b.1)
  have y := le_antisymm (a.2.trans g) b.1
  exact (show along β i t f = f t by rw [w,along_hi hb]).trans
    (show f t = along β j t f by rw [y,along_lo])

theorem bilinear_match (hb : 0 < β) {i j a b : Cell m} {t v : ℝ}
    (it : t ∈ box β i) (jv : v ∈ box β j) (at' : t ∈ box β a) (bv : v ∈ box β b)
    (p : History n) : bilinear β i j p t v = bilinear β a b p t v := by
  rw [bilinear,bilinear,along_match hb it at']
  exact congrArg (along β a t) (funext fun _ => along_match hb jv bv _)

theorem along_error (hb : 0 < β) {i : Cell m} {t : ℝ} (a : t ∈ box β i)
    {f : ℝ → ℝ} {z L : ℝ} (h : ∀ v ∈ box β i, |z-f v| ≤ L) :
    |z - along β i t f| ≤ L := by
  have w := (endpoints hb i).2.1.le
  have q := in_box hb a
  have g := mul_le_mul_of_nonneg_left (h _ (Set.left_mem_Icc.mpr w)) (sub_nonneg.mpr q.2)
  have k := mul_le_mul_of_nonneg_left (h _ (Set.right_mem_Icc.mpr w)) q.1
  rw [show z - along β i t f =
      (1-unitPos β i t)*(z-f (lo β i)) + unitPos β i t*(z-f (hi β i)) by unfold along;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr q.2),abs_of_nonneg q.1]
  exact (add_le_add g k).trans_eq (by ring)

theorem bilinear_error (hn : 0 < n) (hb : 0 < β) {i j : Cell m} {t v r : ℝ}
    (it : t ∈ box β i) (jv : v ∈ box β j) (p : History n)
    (hp : valid β 0 p.count p.tape)
    (hc : ∀ a : Cell m, (Jumps (Ioc (lo β a) (hi β a)) p:ℝ) ≤ n*r) :
    |Q p t v - bilinear β i j p t v| ≤ 4*r := by
  refine along_error hb it (fun s hs => along_error hb jv (fun u hu => ?_))
  have a := cell_change hn p hp it hs (hc i) v
  have b := cell_change hn p hp jv hu (hc j) s
  rw [Q_symm p v s,Q_symm p u s] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by ring))

theorem bilinear_bound (hn : 0 < n) (hb : 0 < β) {i j : Cell m} {t v : ℝ}
    (it : t ∈ box β i) (jv : v ∈ box β j) (p : History n) :
    |bilinear β i j p t v| ≤ 1 := by
  rw [←abs_neg,←zero_sub]
  exact along_error hb it (fun s _ => along_error hb jv (fun u _ => by
    rw [zero_sub,abs_neg];exact overlap_le hn _ _))

-- REPORTS
end SK
end
end
#check SK.along_lo
#print axioms SK.along_lo
#check SK.along_hi
#print axioms SK.along_hi
#check SK.along_match
#print axioms SK.along_match
#check SK.bilinear_match
#print axioms SK.bilinear_match
#check SK.along_error
#print axioms SK.along_error
#check SK.bilinear_error
#print axioms SK.bilinear_error
#check SK.bilinear_bound
#print axioms SK.bilinear_bound
