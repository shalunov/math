import CompletionWeight16410

/-! Explicit completeness of the same zero quotient for internal
Cauchy nets on the positive rational representatives. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

variable {C : GroupCode M} {L f b : M.obj}

theorem constant_basis (D : MetricCuts G d) (N : NetMetric G C d Q L) :
    ∃ f, M.Map f G.carrier C.carrier ∧
    (∀ x, M.mem x G.carrier → ∀ r : Radius M, atR (M.app f x) r = x) ∧
    (∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ q : Radius M,
      q.small L (M.app f x) (M.app f y) ↔ q.small d x y) ∧
    ∀ u, M.mem u C.carrier → ∀ q : Radius M, ∃ x, M.mem x G.carrier ∧ q.small L u (M.app f x) := by
  obtain ⟨p,h⟩ := M.relate G.carrier C.carrier (M.env Q)
    (fun s => ∀ i, M.mem i (s 2) → M.atPair (s 1) i (s 0)) (by sets16410)
  change M.Rel G.carrier C.carrier p (fun x u => ∀ i, M.mem i Q → M.atPair u i x) at h
  obtain ⟨f,F,k⟩ := select h (fun x hx => by
    obtain ⟨u,U,a⟩ := net_const D N.codes hx
    exact ⟨_,(N.read _).mpr U,fun i hi => (a i hi) ▸ (U.1.2 _ hi).2⟩)
  have ev {x} (hx : M.mem x G.carrier) (r : Radius M) : atR (M.app f x) r = x :=
    map_at ((N.read _).mp (F.2 _ hx).1).1 (k _ hx _ (rc_mem N.codes r))
  refine ⟨f,F,fun _ hx => ev hx,?_,?_⟩
  · intro x y hx hy q
    rw [N.dist _ _ (F.2 _ hx).1 (F.2 _ hy).1]
    constructor
    · rintro ⟨a,l,_,p⟩
      obtain ⟨r,z⟩ := p.hit
      rw [ev hx,ev hy] at z
      exact D.upper _ _ hx hy _ _ l z
    intro h
    obtain ⟨a,l,n,p⟩ := D.rounded _ _ hx hy q h
    refine ⟨a,l,n,a,fun r _ => ?_⟩
    dsimp only
    rw [ev hx,ev hy]
    exact p
  intro u hu q
  have U := (N.read _).mp hu
  obtain ⟨a,l,n,_⟩ := D.rounded _ _ G.unit_mem G.unit_mem q (D.diag _ G.unit_mem q)
  obtain ⟨t,h⟩ := U.2 a
  have x := U.val N.codes t
  refine ⟨_,x,(N.dist _ _ hu (F.2 _ x).1 _).mpr ⟨a,l,n,t,fun r lr => ?_⟩⟩
  dsimp only
  rw [ev x]
  exact h r t lr (price_refl _)

theorem diagonal_approximants (N : NetMetric G C d Q L)
    (S : ZeroProjection C H L f) (V : CauchyR H L Q u) (B : M.Map b G.carrier C.carrier)
    (dense : ∀ v, M.mem v C.carrier → ∀ q : Radius M,
      ∃ x, M.mem x G.carrier ∧ q.small L v (M.app b x)) :
    ∃ a, M.Map a Q G.carrier ∧ ∀ q : Radius M,
      q.small L (atR u q) (M.app b (atR a q)) := by
  obtain ⟨r,p⟩ := M.relate Q G.carrier (push M.omega (push M.empty (push u (push b (M.env L)))))
    (fun s => ∀ i j x y, s 0 = M.ordered i j → IsRadius M (s 2) (s 3) i j →
      M.atPair (s 4) (s 0) x → M.atPair (s 5) (s 1) y → CutTest M (s 6) x y i j)
    (by unfold IsRadius CutTest; sets16410)
  change M.Rel Q G.carrier r (fun t z => ∀ i j x y, t = M.ordered i j →
    IsRadius M M.omega M.empty i j → M.atPair u t x → M.atPair b z y → CutTest M L x y i j) at p
  obtain ⟨a,A,k⟩ := select p (fun t ht => by
    by_cases v : ∃ q : Radius M, t = rc q
    · obtain ⟨q,rfl⟩ := v
      obtain ⟨z,hz,h⟩ := dense _ ((S.part _).mp (V.val N.codes q)).1 q
      refine ⟨z,hz,?_⟩
      intro i j x y l _ ix iy
      obtain ⟨rfl,rfl⟩ := ordered_inj l
      rw [← map_at V.1 ix,← map_at B iy]
      exact (cut_test_iff q _ _ _).mpr h
    exact ⟨_,G.unit_mem,fun _ _ _ _ l w _ _ => (v ⟨actual_radius w,l⟩).elim⟩)
  refine ⟨a,A,fun q => ?_⟩
  have z := rc_mem N.codes q
  exact (cut_test_iff q _ _ _).mp (k _ z _ _ _ _ rfl (radius_valid q)
    (V.1.2 _ z).2 (B.2 _ (A.2 _ z).1).2)

theorem quotient_complete (D : MetricCuts G d) (N : NetMetric G C d Q L)
    (S : ZeroProjection C H L f) (V : CauchyR H L Q u) :
    ∃ z, M.mem z H.carrier ∧ ∀ q : Radius M, EventuallyR (fun r => q.small L (atR u r) z) := by
  obtain ⟨b,B,const_eval,c,dense⟩ := constant_basis D N
  obtain ⟨a,A,k⟩ := diagonal_approximants N S V B dense
  have am (q : Radius M) : M.mem (atR a q) G.carrier := (A.2 _ (rc_mem N.codes q)).1
  have bm (q : Radius M) := (B.2 _ (am q)).1
  have um (q : Radius M) := ((S.part _).mp (V.val N.codes q)).1
  have R : CauchyR G d Q a := by
    refine ⟨A,fun q => ?_⟩
    obtain ⟨t,l,n,_⟩ := D.rounded _ _ G.unit_mem G.unit_mem q (D.diag _ G.unit_mem q)
    obtain ⟨s,g⟩ := pad_price N.cuts l n
    obtain ⟨i,h⟩ := V.2 t
    obtain ⟨w,wi,ws⟩ := rmin i s
    refine ⟨w,fun r v lr lv => (c _ _ (am r) (am v) _).mp ?_⟩
    exact g _ _ _ _ (um r) (um v) (bm r) (bm v)
      (h _ _ (exact_radius_compare_trans lr wi) (exact_radius_compare_trans lv wi))
      (N.cuts.upper _ _ (um r) (bm r) _ _ (exact_radius_compare_trans lr ws) (k r))
      (N.cuts.upper _ _ (um v) (bm v) _ _ (exact_radius_compare_trans lv ws) (k v))
  have ac := (N.read _).mpr R
  refine ⟨_,(S.hom.1.2 _ ac).1,fun q => ?_⟩
  obtain ⟨t,h,sum,l⟩ := tiny q
  obtain ⟨s,st,ts,_⟩ := D.rounded _ _ G.unit_mem G.unit_mem t (D.diag _ G.unit_mem t)
  obtain ⟨i,g⟩ := R.2 s
  obtain ⟨w,wi,wt⟩ := rmin i t
  refine ⟨w,fun r lr => ?_⟩
  have near : t.small L (M.app b (atR a r)) a := by
    refine (N.dist _ _ (bm r) ac _).mpr ⟨s,st,ts,i,fun j hj => ?_⟩
    have ev : atR (M.app b (atR a r)) j = atR a r := const_eval _ (am r) j
    dsimp only
    rw [ev]
    exact g _ _ (exact_radius_compare_trans lr wi) hj
  have first := N.cuts.upper _ _ (um r) (bm r) _ _ (exact_radius_compare_trans lr wt) (k r)
  have both := N.cuts.upper _ _ (um r) ac _ _ l
    (N.cuts.triangle _ _ _ (um r) (bm r) ac _ _ _ sum first near)
  exact zero_transfer N.cuts (um r) ac (um r) (S.reps.map.2 _ ac).1
    (N.cuts.diag _ (um r)) (S.reps.near _ ac) q both

end IU16410.DouchaMixed
