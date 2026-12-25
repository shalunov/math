import IU1853Plan

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {s : ℕ → ℕ}

/-- The child condition propagates across arbitrarily many selected
levels, even when several bits are added at a single step. -/
theorem Route.f_prefix (R : Route ι s) (i : ι) {j m : ℕ} {x y : BinNode}
    (hx : x.length = R.a j) (hy : y.length = R.a m) (hp : x <+: y) :
    R.f j i x <+: R.f m i y := by
  have hle : j ≤ m := R.ha.le_iff_le.1 (hx.symm.trans_le (hp.length_le.trans_eq hy))
  induction m, hle using Nat.le_induction generalizing y with
  | base =>
    obtain rfl := hp.eq_of_length (hx.trans hy.symm)
    exact List.prefix_rfl
  | succ m hm ih =>
    have ht : (y.take (R.a m)).length = R.a m := by
      rw [List.length_take,hy,min_eq_left (R.ha (Nat.lt_succ_self m)).le]
    have hp' : x <+: y.take (R.a m) :=
      List.prefix_take_iff.2 ⟨hp,hx.trans_le (R.ha.monotone hm)⟩
    exact (ih ht hp').trans ((List.prefix_append _ _).trans (R.child m i y hy))

theorem Route.push_prefix (R : Route ι s) (i : ι) {x y : BinNode}
    (hx : InTree R.a x) (hy : InTree R.a y) (hp : x <+: y) :
    R.push i x <+: R.push i y := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨m,hm⟩ := hy
  rw [R.push_eq i hj,R.push_eq i hm]
  exact R.f_prefix i hj hm hp

theorem Route.push_onTree (R : Route ι s) {M : ι → Set BinNode} (ht : OnTree R.a M) :
    OnTree s (fun i => R.push i '' M i) := by
  rintro i _ ⟨x,hx,rfl⟩
  obtain ⟨j,hj⟩ := ht i x hx
  refine ⟨R.L j,?_⟩
  rw [R.push_eq i hj]
  exact R.level j i x hj

/-- Every ambient immediate successor in the scheduled tree has its
full block of new bits represented by a child in the source tree. -/
theorem Route.lift_child (R : Route ι s) (i : ι) {j : ℕ} {x u : BinNode}
    (hx : x.length = R.a j) (hu : u.length = s (R.L j + 1)) (hp : R.f j i x <+: u) :
    ∃ w : BinNode, w.length = R.a (j+1) ∧ x <+: w ∧ u <+: R.push i w := by
  obtain ⟨v,rfl⟩ := hp
  rw [List.length_append,R.level j i x hx] at hu
  have hw : (x ++ v).length = R.a (j+1) := by
    rw [List.length_append,hx,R.width,← hu,Nat.add_sub_cancel_left]
  refine ⟨x ++ v,hw,List.prefix_append _ _,?_⟩
  rw [R.push_eq i hw]
  have hc := R.child j i _ hw
  rw [← hx,List.take_left,List.drop_left] at hc
  exact hc

/-- Above each chosen root, a cover of all next-level words pushes to
a cover of all immediate ambient successors, before any skipped levels. -/
theorem Route.push_coversAbove (R : Route ι s) {j : ℕ} {r : ι → BinNode}
    (hr : ∀ i, (r i).length = R.a j) {M : ι → Set BinNode}
    (ht : OnTree R.a M) (hc : CoversAbove R.a (j+1) r M) :
    CoversAbove s (R.L j + 1) (fun i => R.f j i (r i)) (fun i => R.push i '' M i) := by
  intro i u hu hp
  obtain ⟨w,hw,hrw,huw⟩ := R.lift_child i (hr i) hu hp
  obtain ⟨z,hz,hwz⟩ := hc i w hw hrw
  exact ⟨R.push i z,⟨z,hz,rfl⟩,huw.trans (R.push_prefix i ⟨j+1,hw⟩ (ht i z hz) hwz)⟩

theorem Route.push_cover (R : Route ι s) (h0 : s 0 = 0)
    {M : ι → Set BinNode} (ht : OnTree R.a M) (hc : Covers R.a 1 M) :
    OnTree s (fun i => R.push i '' M i) ∧ Covers s 1 (fun i => R.push i '' M i) := by
  have hr (_ : ι) : ([] : BinNode).length = R.a 0 := R.a0.symm
  have hc' := R.push_coversAbove (r := fun _ => []) hr ht (fun i x hx _ => hc i x hx)
  rw [R.L0] at hc'
  refine ⟨R.push_onTree ht,?_⟩
  intro i u hu
  have he : R.f 0 i [] = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [R.level 0 i [] (hr i),R.L0,h0]
  exact hc' i u hu (by change R.f 0 i [] <+: u; rw [he]; exact List.nil_prefix)

#print axioms Route.f_prefix
#print axioms Route.push_prefix
#print axioms Route.lift_child
#print axioms Route.push_coversAbove
#print axioms Route.push_cover

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
