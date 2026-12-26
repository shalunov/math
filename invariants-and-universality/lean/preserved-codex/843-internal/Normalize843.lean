import Family843
open IU842
noncomputable section
namespace IU843FO
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {V : Type u} [S : L.Structure V] {z w X m t B u : V}
variable {h : ZF z w}

theorem full_sup (lt : law z w (allY X) t) (unit : mass h t X ≤ 1)
    (pos : 0 < mass h t X) (hb : ∀ m, e m B ↔ Scaled h X t m)
    (lu : lawSup z w X B u) : mass h u X = 1 := by
  have lb (m) (mb : e m B) := ((hb m).mp mb).1
  have ux := lu.2 _ _ (h.atMass lu.1 (sub.refl X))
  have upper : mass h u X ≤ 1 := h.supLe lb _ 1 ux (fun m mb => ((hb m).mp mb).2.1)
  by_contra ne
  obtain ⟨p,p0,le⟩ := Mass.gap (lt_of_le_of_ne upper ne)
  obtain ⟨d,pd,small⟩ := small_fee (show 0 < Mass.real p from by
    rw [← Mass.realZero]; exact Mass.realLt p0)
  have gap : mass h u X + (1 : Mass h).divN pd ≤ 1 :=
    (add_le_add le_rfl small.le).trans le
  have room (m) (mb : e m B) : mass h m X + (mass h t X).divN pd ≤ mass h u X := by
    have b := h.leSup (lb m mb) mb (.refl X) _ ux
    obtain ⟨q,sq,eq⟩ := increase_scaled lt unit pd ((hb m).mp mb)
      ((add_le_add b le_rfl).trans gap)
    rw [← eq]
    exact h.leSup sq.1 ((hb q).mpr sq) (.refl X) _ ux
  obtain ⟨r,er⟩ := split_mass ((mass h t X).divN pd) (mass h u X)
    ((le_add_of_nonneg_left (Mass.nn _)).trans (room t ((hb t).mpr (scaled_self h lt unit))))
  have ur : mass h u X ≤ r := by
    apply h.supLe lb _ _ ux
    intro m mb
    apply le_of_add_le_add_left (a:=(mass h t X).divN pd)
    rw [er,add_comm]
    exact room m mb
  have nz := fun he => pos.ne' (((mass h t X).divZeroIff pd).mp he)
  exact (lt_add_of_pos_left r (lt_of_le_of_ne (Mass.nn _) (Ne.symm nz))).not_ge
    (er.le.trans ur)

theorem scaled_bound {d : NN h} (pd : 0 < d) (small : (1 : Mass h).divN pd < mass h t X)
    (sm : Scaled h X t m) (A : V) (ax : sub A X) :
    (mass h m A).divN pd ≤ mass h t A := by
  obtain ⟨_,bd,i,j,hi,hj,hA⟩ := sm
  have eqA (a) (ha : sub a X) :
      ((mass h m a).divN pd).divN hi = (mass h t a).divN (mul_pos hj pd) := by
    rw [divide_twice,show (mass h m a).divN (mul_pos pd hi) =
      (mass h m a).divN (mul_pos hi pd) from by congr 1; exact mul_comm d i,
      ← divide_twice _ hi pd,hA a ha,divide_twice]
  have ij : i ≤ j*d := by
    by_contra no
    apply (lt_of_le_of_lt (Mass.divMono pd bd) small).not_ge
    apply (divide_order hi).mp
    rw [eqA X (.refl _)]
    exact divide_anti _ _ _ (le_of_not_ge no)
  apply (divide_order hi).mp
  rw [eqA A ax]
  exact divide_anti _ _ _ ij

/-- For a nonzero subprobability obtain a probability whose fixed
positive integral fraction is dominated on every internal event. -/
theorem normalize (h : ZF z w) (lt : law z w (allY X) t) (unit : mass h t X ≤ 1)
    (pos : 0 < mass h t X) :
    ∃ u, prob z w (allY X) X u ∧ ∃ (d : NN h) (pd : 0 < d),
      ∀ A, sub A X → (mass h u A).divN pd ≤ mass h t A := by
  obtain ⟨B,hb⟩ := scaled_family h lt
  obtain ⟨u,lu⟩ := scaled_sup h lt unit hb
  have full := full_sup lt unit pos hb lu
  obtain ⟨d,pd,small⟩ := small_fee pos
  have up := h.atMass lu.1 (sub.refl X)
  rw [full] at up
  refine ⟨u,⟨lu.1,_,Mass.isOne,up⟩,d,pd,?_⟩
  intro A ax
  apply h.compareCuts (Mass.divN _ _).ok (mass h t A).ok
  intro p hp
  obtain ⟨y,hy,o⟩ := ((mass h u A).readDiv pd p).mp hp
  obtain ⟨m,r,mb,ar,yr⟩ := (lu.2 A _ (h.atMass lu.1 ax) y).mp hy
  rw [← h.valMass ((hb m).mp mb).1 ar] at yr
  exact G.liftSub (scaled_bound pd small ((hb m).mp mb) A ax)
    (((mass h m A).readDiv pd p).mpr ⟨y,yr,o⟩)

end IU843FO
