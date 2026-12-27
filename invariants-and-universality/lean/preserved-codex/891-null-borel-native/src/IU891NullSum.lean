import IU891NullCuts

/-! Exact contents of finite disjoint unions at every internal rational
    threshold. The lower inequality uses one common positive gap and
    the two low-threshold approximations, including their zero cases. -/
open IU823FO (Model N S Real)
open IU.SmallTests (BorelSet NullBorel PositiveAt DisjointIn JoinSet)
open IU822Internal IU822Internal.DiagProb IU822Internal.Fair
open IU862.Native.Bridge
open IU821FO (pow pow_pos)
noncomputable section
namespace IU891.Timed.NullTransfer
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U O a b c d f s t r w x y μ ν : M.obj}
variable {n i j k l m : N M}
open IU891.Timed.Budget

theorem sum_read (ad : IU823FO.AD M) (a : BorelSet X (bits M) M.omega)
    (b : BorelSet Y (bits M) M.omega) (dis : DisjointIn X Y) (join : JoinSet U X Y)
    {p q : Q (native_zf M)}
    (px : ∀ t : Q (native_zf M), below X t ↔ t < p)
    (qy : ∀ t : Q (native_zf M), below Y t ↔ t < q) (t : Q (native_zf M)) :
    below U t ↔ t < p + q := by
  have hc := finite_content (native_zf M)
  have rx := regular_borel (native_zf M) (native_internal_ad ad) hc
    ((borel_iff (graph_cantor M)).mpr a)
  have ry := regular_borel (native_zf M) (native_internal_ad ad) hc
    ((borel_iff (graph_cantor M)).mpr b)
  rw [hc.split rx ry join dis]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    have le₁ : u ≤ p := hu.elim (fun e => e.symm ▸ p.nonneg) fun e => ((px u).mp e).le
    have le₂ : v ≤ q := hv.elim (fun e => e.symm ▸ q.nonneg) fun e => ((qy v).mp e).le
    exact lt_of_lt_of_le h (Q.add_le_add le₁ le₂)
  · intro h
    obtain ⟨e,he,gap⟩ := Q.gap h
    obtain ⟨u,hu,cu⟩ := low_threshold rx.1 he
    obtain ⟨v,hv,cv⟩ := low_threshold ry.1 he
    have up : p ≤ u+e := Q.not_lt.mp fun l => ((px _).mpr l).not_cover cu
    have vq : q ≤ v+e := Q.not_lt.mp fun l => ((qy _).mpr l).not_cover cv
    refine ⟨u,v,hu,hv,?_⟩
    have h' := lt_of_lt_of_le gap (Q.add_le_add up vq)
    rw [show u+e+(v+e) = u+v+e+e by ac_rfl] at h'
    exact (Q.add_lt_add_iff_right e).mp ((Q.add_lt_add_iff_right e).mp h')

theorem exact_insert (ad : IU823FO.AD M) (hm : fairCoin μ)
    (a : BorelSet X (bits M) M.omega) (b : BorelSet Y (bits M) M.omega)
    (dis : DisjointIn X Y) (join : JoinSet U X Y)
    (px : ExactMass μ X j n) (qy : ExactMass μ Y 1 n) : ExactMass μ U (S j) n := by
  apply (exact_iff ad hm (BorelSet.join join a b) _ _).mpr
  intro t
  have s := sum_read ad a b dis join ((exact_iff ad hm a j n).mp px)
    ((exact_iff ad hm b 1 n).mp qy) t
  exact s.trans ⟨fun l => lt_of_lt_of_le l (weight_succ j n).1,
    fun l => lt_of_lt_of_le l (weight_succ j n).2⟩

theorem exact_empty (hm : fairCoin μ) (n : N M) : ExactMass μ M.empty 0 n := by
  intro i l _
  rw [IU862.Native.Arithmetic.zero_mul]
  obtain ⟨_,_,_,_,empty,_⟩ := as_probability (graph_cantor M) hm.1
  refine iff_of_false ?_ (IU823FO.lt0 _)
  rintro ⟨v,h,p,_,hp⟩
  exact empty _ _ M.empty_spec h p hp

theorem exact_cell (ad : IU823FO.AD M) (hm : fairCoin μ) (hw : M.sub w n.v) :
    BorelSet (cell n w) (bits M) M.omega ∧ ExactMass μ (cell n w) 1 n := by
  obtain ⟨u,hu,cu⟩ := graph_cell hw
  have c := graph_cantor M
  have b := (borel_iff c).mp (as_cylinder c ⟨_,_,two_binary M,n.ok,hu⟩ cu)
  refine ⟨b,(exact_iff ad hm b 1 n).mpr ?_⟩
  obtain ⟨z,hz,e⟩ := extend_short hu
  have sub : IU.SmallTests.Sub u z := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := ((map_iff.mp hu).1 p).mp hp
    exact get_iff.mp (e k hk ((omega M).closed (IU891.Timed.zf M) n.ok _ hk))
  have binary := (binary_mem c z).mp ((cantor_iff c z).mpr hz)
  have cyl := (cyl_iff c n.ok hz hu sub).mpr cu
  obtain ⟨d,pd⟩ := twoPower_exists (native_zf M) (nat_iff.mpr n.ok)
  obtain rfl := power_value n pd
  apply (finite_content (native_zf M)).wt_below
  change mass (cell n w) (number 1).val (pow n).v
  rw [number_one]
  exact mass_cylinder (native_zf M) binary (nat_iff.mpr n.ok) cyl pd

end IU891.Timed.NullTransfer
