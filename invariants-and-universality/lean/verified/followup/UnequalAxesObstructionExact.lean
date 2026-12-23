module
public import UnequalAxesMiddleBoundExact
public import BinaryOmissionRankExact

@[expose] public section
universe u

namespace InvariantsUniversality.UnequalAxes
open InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal

def TwoAxesUnbounded {k : Cardinal.{u}} {A B : Type u} (w : A → B → Rank k) : Prop :=
  ∀ g : A → Rank k, ∀ h : B → Rank k, ∃ x y, max (g x) (h y) < w x y

theorem lift_two_axes_obstruction {k : Cardinal.{u}} (hk : k.IsSingular)
    {I : Type u} [Finite I] {X : I → Type u} {a b : I} (hab : a ≠ b)
    (hX : ∀ i, Nonempty (X i)) {w₂ : X a → X b → Rank k} (hw : TwoAxesUnbounded (k := k) w₂) :
    ¬ ProjectionBounded (projections X) (fun x => w₂ (x a) (x b)) := by
  classical
  rintro ⟨h, hh⟩
  let base (i : I) : X i := (hX i).some
  have hbnd : #I < (k.ord.cof).ord.cof := by
    rw [Ordinal.cof_ord_cof]
    exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).trans_le (cof_infinite hk)
  obtain ⟨q, hq⟩ := small_family_bounded_in_ordinal hbnd (fun i => h i (base i))
  obtain ⟨x, y, hxy⟩ := hw (fun x => max q (h a x)) (fun y => max q (h b y))
  let v := Function.update (Function.update base a x) b y
  have ha : v a = x := by simp [v, Function.update_of_ne hab]
  have hb : v b = y := by simp [v]
  obtain ⟨i, hi⟩ := hh v
  change w₂ (v a) (v b) ≤ h i (v i) at hi
  rw [ha, hb] at hi
  have upper : h i (v i) ≤ max (max q (h a x)) (max q (h b y)) := by
    by_cases hia : i = a
    · subst i
      rw [ha]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · by_cases hib : i = b
      · subst i
        rw [hb]
        exact (le_max_right _ _).trans (le_max_right _ _)
      · have hv : v i = base i := by simp [v, Function.update_of_ne hib, Function.update_of_ne hia]
        rw [hv]
        exact (hq i).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact hxy.not_ge (hi.trans upper)

theorem two_axes_mu_and_large_unbounded {k : Cardinal.{u}} (hk : k.IsSingular)
    {A B : Type u} (hA : #A = k.ord.cof) (hB : boundingNumber k.ord.cof ≤ #B) :
    ∃ w : A → B → Rank k, TwoAxesUnbounded (k := k) w := by
  classical
  let e : A ≃ Rank k := (Cardinal.eq.mp (hA.trans (rank_card k).symm)).some
  obtain ⟨J, f, hJ, hf⟩ := exists_minimal_unbounded_family (cof_infinite hk)
  have hJne : Nonempty J := by
    by_contra h
    have hJempty := not_nonempty_iff.mp h
    exact hf ⟨id, fun j => (hJempty.false j).elim⟩
  let _ := hJne
  let j := ((Cardinal.le_def J B).mp (hJ.trans_le hB)).some
  let d := Function.invFun j
  have hd : Function.LeftInverse d j := Function.leftInverse_invFun j.injective
  let w (x : A) (y : B) := f (d y) (e x)
  refine ⟨w, fun g h => ?_⟩
  by_contra! no
  apply hf
  let g' (r : Rank k) := max (g (e.symm r)) r
  refine ⟨g', fun i => ⟨h (j i), fun r hr => ?_⟩⟩
  have hh := no (e.symm r) (j i)
  change w (e.symm r) (j i) ≤ _ at hh
  change f (d (j i)) (e (e.symm r)) ≤ _ at hh
  rw [hd i, e.apply_symm_apply] at hh
  change f i r ≤ max (g (e.symm r)) r
  exact hh.trans (max_le (le_max_left _ _) (hr.trans (le_max_right _ _)))

theorem two_axes_both_above_mu_unbounded {k : Cardinal.{u}} (hk : k.IsSingular)
    {A B : Type u} (hA : k.ord.cof < #A) (hB : k.ord.cof < #B) :
    ∃ w : A → B → Rank k, TwoAxesUnbounded (k := k) w := by
  classical
  let T := Label (Order.succ k.ord.cof)
  have hT : #T = Order.succ k.ord.cof := label_card _
  let _ : Nonempty T := Cardinal.mk_ne_zero_iff.mp
    (by rw [hT]; exact (aleph0_pos.trans_le ((cof_infinite hk).trans (Order.le_succ _))).ne')
  let e := ((Cardinal.le_def T A).mp (hT.trans_le (Order.succ_le_of_lt hA))).some
  let f := ((Cardinal.le_def T B).mp (hT.trans_le (Order.succ_le_of_lt hB))).some
  let d := Function.invFun e
  let d' := Function.invFun f
  have hd : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
  have hd' : Function.LeftInverse d' f := Function.leftInverse_invFun f.injective
  obtain ⟨w, hw⟩ := OmittedGraph.exists_unbounded_singular_square_rank (cof_infinite hk)
  refine ⟨fun a b => w (d a) (d' b), ?_⟩
  intro g h
  obtain ⟨x, y, hxy⟩ := hw (fun x => g (e x)) (fun y => h (f y))
  refine ⟨e x, f y, ?_⟩
  change max (g (e x)) (h (f y)) < w (d (e x)) (d' (f y))
  rwa [hd x, hd' y]

end InvariantsUniversality.UnequalAxes

#print axioms InvariantsUniversality.UnequalAxes.lift_two_axes_obstruction
#print axioms InvariantsUniversality.UnequalAxes.two_axes_mu_and_large_unbounded
#print axioms InvariantsUniversality.UnequalAxes.two_axes_both_above_mu_unbounded
