import P223Site
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

theorem diffuse_rebased (ad : AD M) (f : isMap M Y) (h : DiffuseLaw Y x) :
    AE M (fun u => DiffuseLaw Y (join x u)) := by
  apply (diffuse_rebase ad (graphOne_unary f) x (graphOne_diffuse h)).imp
  intro u t d
  apply (t d).imp
  intro z w e
  apply w
  rw [out,graphOne_at,single_mem]
  exact e.symm

theorem shifted_full (ad : AD M) (x : Real M) (Y : M.obj)
    (p : ¬AE M (fun u => ¬charged Y (join x u) (degree (join x u)))) :
    AE M (fun u => charged Y (join x u) (degree (join x u))) := by
  have c := finite_countable (single_fin M M.empty)
  apply (zero_one_of_ad M ad c (fun t =>
    charged Y (join x (row M t M.empty)) (degree (join x (row M t M.empty))))
    (by unfold charged Lower Positive row; cp223) ?_).resolve_right (pos_iff.mpr p)
  intro r t _ _ e
  have k := jcong (x:=x) rfl (tail_degree (e _ (single_mem.mpr rfl)))
  rw [k]
  unfold charged
  have q (s : M.obj) := jcong k (x:=join x (row M r M.empty))
    (p:=row M s M.empty) rfl
  simp only [q]

/-- A positive set of rebased fixed-oracle successes already gives
almost sure recovery of the complete translated input by symmetry. -/
theorem shifted_recovers (ad : AD M) (x : Real M) (Y : M.obj)
    (p : ¬AE M (fun u => ¬charged Y (join x u) (degree (join x u)))) :
    AE M (fun z => Cone M (join x z) (value Y x z)) := by
  have b : AE M (fun u => Above (graphOne M Y) (join x u)) := by
    apply (shifted_full ad x Y p).imp
    intro u h
    apply ((charged_iff ad _ _ _).mp h).imp
    intro v a d m
    rw [out,graphOne_at,single_mem] at m
    rw [m]
    exact (lower_degree _ _).mp a
  apply (combine ad (graphOne M Y) x b).imp
  intro z k
  exact k _ (by rw [out,graphOne_at,single_mem]; rfl)

theorem rebased_failure (ad : AD M) (f : isMap M Y) (h : DiffuseLaw Y x)
    (m : AE M (fun z => ¬Cone M (join x z) (value Y x z))) :
    AE M (fun u => DiffuseLaw Y (join x u) ∧ ¬charged Y (join x u) (degree (join x u))) := by
  apply (diffuse_rebased ad f h).both
  apply byContradiction
  intro p
  obtain ⟨_,l,k⟩ := (m.both (shifted_recovers ad x Y p)).choose
  exact l k

theorem absent_site (ad : AD M) (c : CountableIn M I) (hi : M.mem i I)
    (n : ¬Hit M I a Y i) :
    Typical M (erase M I i) (fun r => AE M (fun z =>
      ¬Cone M (join (row M a i) z) (value (inserted M I a Y i r) (row M a i) z))) := by
  have j : Complement M I (single M i) (erase M I i) := diff_spec _ _ _
  have p : Typical M I (fun r => ¬ Cone M (X M a r i) (Output M I a Y r)) :=
    not_not.mp (mt pos_iff.mpr n)
  apply ((section_iff (sections_of_ad M ad) c (retained j) (omitted hi j)
    (P:=fun r => ¬ Cone M (X M a r i) (Output M I a Y r)) (by unfold X row Output; cp223)).mp p).imp
  intro r _ k
  rw [ae_at i]
  apply k.imp
  intro t _ u
  rw [insert_value]
  rwa [redraw_splice j,X,redraw_at hi,ite_eq_left rfl] at u

theorem site_failure (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (hi : M.mem i I) (h : Positive M (extended M I) (changed M I a Y i)) (n : ¬Hit M I a Y i) :
    Typical M (erase M I i) (fun r => AE M (fun u =>
      let R := inserted M I a Y i r
      let b := join (row M a i) u
      DiffuseLaw R b ∧ ¬charged R b (degree b))) :=
  (typical_pair (diffuse_site ad c hi h) (absent_site ad c hi n)).imp
    fun r _ z => rebased_failure ad (insert_isMap y a i r) z.1 z.2

end IU223FO.Project
