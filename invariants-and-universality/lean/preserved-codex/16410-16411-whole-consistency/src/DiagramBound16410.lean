import WordCard16410

/-! The complete internal roster of signed diagrams on a fixed alphabet
and the GCH bound on its restrictions to smaller alphabets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {k A d i : M.obj}

/- The cut part of InternalDouchaPseudometric16410.raw_of_bimetric
depends only on these eight predicates. -/
theorem raw_of_cuts {G : GroupCode M} (B : MetricCuts G d) :
    RawBiPseudo M G.carrier G.mul d M.omega M.empty M.one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨q,h⟩ := B.finite x y hx hy
    exact ⟨q.num,q.den,radius_valid q,(cut_test_iff q _ _ _).mpr h⟩
  · intro x y a b c e hx hy hab hce le cut
    let q := actual_radius hab
    let r := actual_radius hce
    exact (cut_test_iff r _ _ _).mpr
      (B.upper x y hx hy q r ((compare_iff q r).mp le) ((cut_test_iff q _ _ _).mp cut))
  · intro x y a b hx hy hab cut
    let q := actual_radius hab
    obtain ⟨r,le,no,ev⟩ := B.rounded x y hx hy q ((cut_test_iff q _ _ _).mp cut)
    exact ⟨r.num,r.den,radius_valid r,(compare_iff r q).mpr le,fun h => no ((compare_iff q r).mp h),
      (cut_test_iff r _ _ _).mpr ev⟩
  · intro x a b hx hab
    let q := actual_radius hab
    exact (cut_test_iff q _ _ _).mpr (B.diag x hx q)
  · intro x y a b hx hy hab cut
    let q := actual_radius hab
    exact (cut_test_iff q _ _ _).mpr (B.symm x y hx hy q ((cut_test_iff q _ _ _).mp cut))
  · intro x y z a b c d' e f hx hy hz hab hcd hef sum l r
    let q := actual_radius hab
    let p := actual_radius hcd
    let u := actual_radius hef
    exact (cut_test_iff u _ _ _).mpr (B.triangle x y z hx hy hz q p u ((add_iff q p u).mp sum)
      ((cut_test_iff q _ _ _).mp l) ((cut_test_iff p _ _ _).mp r))
  · intro a x y u v c e ha hx hy p q ce
    let r := actual_radius ce
    have u' := (mul_values_iff G ha hx).mp p
    have v' := (mul_values_iff G ha hy).mp q
    rw [← u',← v']
    exact (cut_test_iff r _ _ _).trans ((B.left a x y ha hx hy r).trans (cut_test_iff r _ _ _).symm)
  · intro a x y u v c e ha hx hy p q ce
    let r := actual_radius ce
    have u' := (mul_values_iff G hx ha).mp p
    have v' := (mul_values_iff G hy ha).mp q
    rw [← u',← v']
    exact (cut_test_iff r _ _ _).trans ((B.right a x y ha hx hy r).trans (cut_test_iff r _ _ _).symm)

def RawDomain (M : ZFCModel.{0}) (G d o z : M.obj) : Prop :=
  ∀ t, M.mem t d → ∃ x y u v i j, t = M.ordered u v ∧ u = M.ordered x y ∧ v = M.ordered i j ∧
    M.mem x G ∧ M.mem y G ∧ IsRadius M o z i j

theorem dRawDomain (M : ZFCModel.{0}) (G d o z : Nat) :
    M.D (fun s => RawDomain M (s G) (s d) (s o) (s z)) := by
  unfold RawDomain IsRadius
  sets16410

theorem domain_iff {G : GroupCode M} :
    RawDomain M G.carrier d M.omega M.empty ↔ ExactDomain G d := by
  constructor
  · intro r t ht
    obtain ⟨x,y,_,_,_,_,rfl,rfl,rfl,hx,hy,rad⟩ := r _ ht
    exact ⟨_,_,hx,hy,actual_radius rad,rfl⟩
  intro r t ht
  obtain ⟨x,y,hx,hy,q,rfl⟩ := r _ ht
  exact ⟨x,y,_,_,q.num,q.den,rfl,rfl,rfl,hx,hy,radius_valid q⟩

def CutSpace (G : GroupCode M) (D : M.obj) : Prop :=
  ∀ d, M.mem d D ↔ ExactDomain G d

theorem cut_space (G : GroupCode M) :
    ∃ D, CutSpace G D ∧ ∀ k, M.InfiniteCard k → M.AtMost G.carrier k → M.AtMost D (M.power k) := by
  obtain ⟨P,p⟩ := M.cartesian G.carrier G.carrier
  obtain ⟨Q,q⟩ := M.cartesian M.omega M.omega
  obtain ⟨W,w⟩ := M.cartesian P Q
  obtain ⟨D,h⟩ := M.cut (M.power W) (push G.carrier (push M.omega (M.env M.empty)))
    (fun s => RawDomain M (s 1) (s 0) (s 2) (s 3)) (dRawDomain M 1 0 2 3)
  refine ⟨D,?_,?_⟩
  · intro d
    rw [h]
    constructor
    · exact fun j => domain_iff.mp j.2
    intro b
    refine ⟨(M.laws.power_spec _ _).mpr ?_,domain_iff.mpr b⟩
    intro t ht
    obtain ⟨x,y,hx,hy,a,rfl⟩ := b t ht
    exact (w _).mpr ⟨_,_,(p _).mpr ⟨_,_,hx,hy,rfl⟩,(q _).mpr ⟨_,_,a.numNat,a.denNat,rfl⟩,rfl⟩
  intro k hk g
  have m := sub_bound (omega_sub hk)
  exact ZFCModel.trans (sub_bound (fun _ b => ((h _).mp b).1))
    (power_mono (prod_small hk w (prod_small hk p g g) (prod_small hk q m m)))

theorem all_diagrams (G : GroupCode M) :
    ∃ F, ∀ d, M.mem d F ↔ ExactDomain G d ∧ MetricCuts G d := by
  obtain ⟨D,H,_⟩ := cut_space G
  obtain ⟨F,h⟩ := M.cut D (push G.carrier (push G.mul (push M.omega (push M.empty (M.env M.one)))))
    (fun s => RawBiPseudo M (s 1) (s 2) (s 0) (s 3) (s 4) (s 5)) (dRawBiPseudo M 1 2 0 3 4 5)
  refine ⟨F,?_⟩
  intro d
  rw [h,H]
  exact and_congr_right (fun _ => ⟨metric_cuts_of_raw,raw_of_cuts⟩)

theorem small_level (hk : M.InfiniteCard k) (unc : M.mem M.omega k) (hi : M.mem i k) :
    ∃ a, M.InfiniteCard a ∧ M.mem a k ∧ M.AtMost (M.succ i) a := by
  obtain ⟨j,jk,ij⟩ := larger hk hi
  have jOrd := ord_mem hk.1.1 jk
  have sj : M.sub (M.succ i) j := fun x hx =>
    ((M.mem_succ _ _).mp hx).elim (jOrd.1 _ ij _) (fun e => e.symm ▸ ij)
  obtain ⟨c,card,⟨f,F,inj,_⟩,le⟩ := initial jOrd
  have ck : M.mem c k := le.elim (fun e => e.symm ▸ jk) (hk.1.1.1 _ jk _)
  have small : M.AtMost (M.succ i) c := ZFCModel.trans (sub_bound sj) ⟨f,F,inj⟩
  rcases hk.1.1.2.2 _ _ ck unc with eq|lt|gt
  · exact ⟨_,⟨card,.inl eq⟩,ck,small⟩
  · exact ⟨M.omega,⟨M.omega_card,.inl rfl⟩,unc,ZFCModel.trans small (sub_bound (M.omega_ord.1 _ lt))⟩
  exact ⟨c,⟨card,.inr gt⟩,ck,small⟩

theorem sublevel_cut_bound (gch : M.GCH) (hk : M.InfiniteCard k) (unc : M.mem M.omega k)
    (hi : M.mem i k) (T : SignedGroupChart M (M.succ i)) :
    ∃ D, CutSpace T.group D ∧ M.AtMost D k := by
  obtain ⟨a,ha,ak,le⟩ := small_level hk unc hi
  obtain ⟨b,next,⟨_,F,I,_⟩⟩ := gch a ha
  have bk : M.sub b k := (next.2.2 _ hk.1 ak).elim
    (fun e _ h => e ▸ h) (hk.1.1.1 _)
  obtain ⟨D,H,h⟩ := cut_space T.group
  exact ⟨D,H,ZFCModel.trans (h _ ha (signed_size T ha le)) (ZFCModel.trans ⟨_,F,I⟩ (sub_bound bk))⟩
end IU16410.DouchaMixed
