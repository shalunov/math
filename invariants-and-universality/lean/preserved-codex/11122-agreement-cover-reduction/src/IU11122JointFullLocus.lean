import IU11122ProductSectionMaps

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

theorem all_levels_full (pr : Probability V.toSets y b μ) (ma : V.mem a b) (me : V.mem e b)
    (mw : V.Map W X b) (px : V.Product V.omega S X) (mz : V.mem z S)
    (full : ∀ n, V.mem n V.omega → Stronger V.toSets μ a (V.app W (V.ordered n z)))
    (sub : ∀ t, V.mem t y → (∀ n, V.mem n V.omega → V.mem t (V.app W (V.ordered n z))) →
      V.mem t e) : Stronger V.toSets μ a e := by
  obtain ⟨r,rel⟩ := V.relate V.omega b (push W (push a (V.env z)))
    (fun s => ∃ i u, i = V.ordered (s 0) (s 4) ∧ V.atPair (s 2) i u ∧
      Diff V.toSets (s 3) u (s 1)) (by unfold Diff; int16410)
  obtain ⟨d,md,read⟩ := select rel (by
    intro n mn
    have mem := (px _).mpr ⟨_,_,mn,mz,rfl⟩
    obtain ⟨t,ht,_⟩ := full n mn
    exact ⟨_,pr.1.2.2.1 _ _ _ ma (mw.2 _ mem).1 ht,_,_,rfl,(mw.2 _ mem).2,ht⟩)
  have row (n) (mn : V.mem n V.omega) :
      Diff V.toSets a (V.app W (V.ordered n z)) (V.app d n) := by
    obtain ⟨i,u,rfl,edge,dif⟩ := read n mn
    change V.atPair W (V.ordered n z) u at edge
    rw [map_at mw edge]
    exact dif
  obtain ⟨v,mv,un,nul⟩ := null_patch_union pr md (by
    intro n mn
    obtain ⟨t,ht,h⟩ := full n mn
    have eq : V.app d n = t := V.laws.ext _ _ fun u => (row n mn u).trans (ht u).symm
    rwa [eq])
  obtain ⟨l,hl⟩ := difference V.laws a e
  refine ⟨l,hl,?_⟩
  have sb : V.sub l v := by
    intro t mt
    obtain ⟨ta,te⟩ := (hl _).mp mt
    have ty := (V.laws.power_spec _ _).mp (pr.1.1 _ ma) _ ta
    by_contra no
    exact te (sub _ ty fun n mn => Classical.byContradiction fun miss =>
      no ((un _).mpr ⟨_,mn,(row n mn _).mpr ⟨ta,miss⟩⟩))
  have bound := measure_mono pr (pr.1.2.2.1 _ _ _ ma me hl) mv sb
  rw [nul] at bound
  exact empty_bound bound

structure JointFullLocus (V : ZFCModel.{0}) (S c y b μ a W B Y δ D e L R : V.obj) : Prop where
  product : IU11121.Product V.toSets S c y b Y δ
  levels : V.Map D V.omega δ
  vertical : ∀ n, V.mem n V.omega → ∀ z t, V.mem z S → V.mem t y →
    (V.atPair (V.app D n) z t ↔ V.mem t (V.app W (V.ordered n z)))
  measured : V.mem e δ
  intersection : ∀ w, V.mem w e ↔ V.mem w Y ∧ ∀ n, V.mem n V.omega → V.mem w (V.app D n)
  parameterSections : V.Map L S b
  realSections : V.Map R y c
  parameters : ∀ z, V.mem z S → ∀ t, V.mem t (V.app L z) ↔ V.mem t y ∧ V.atPair e z t
  reals : ∀ t, V.mem t y → ∀ z, V.mem z (V.app R t) ↔ V.mem z S ∧ V.atPair e z t
  full : ∀ z, V.mem z B ↔ V.mem z S ∧ Stronger V.toSets μ a (V.app L z)

theorem joint_full_locus (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (pr : Probability V.toSets y b μ)
    (mf : V.Map f V.omega b) (tb : SectionTable V S b q H f X W)
    (pos : Positive V.toSets b μ a)
    (loc : ∀ z, V.mem z B ↔ V.mem z S ∧
      ∀ n, V.mem n V.omega → Stronger V.toSets μ a (V.app W (V.ordered n z))) :
    ∃ Y δ D e L R, JointFullLocus V S c y b μ a W B Y δ D e L R := by
  obtain ⟨Y,δ,D,prod,md,levels⟩ := joint_section_graph rc book rq pr.1 mf tb
  obtain ⟨e,me,read⟩ := cover_intersection prod.2.1 md
  obtain ⟨o,mo,_⟩ := projection_zero hs
  obtain ⟨u,mu⟩ := inhabited_of_ne (V := V) (a := a) (by
    intro eq
    exact pos.2 (by rw [eq,pr.2.2.2.1]))
  have uy := (V.laws.power_spec _ _).mp (pr.1.1 _ pos.1) _ mu
  obtain ⟨L,R,ml,mr,lp,rp⟩ := section_maps (both_sections pr.1 rc.1 prod me mo uy)
  refine ⟨Y,δ,D,e,L,R,prod,md,levels,me,read,ml,mr,lp,rp,?_⟩
  intro z
  rw [loc z]
  refine and_congr_right fun mz => ?_
  constructor
  · intro all
    refine all_levels_full pr pos.1 (ml.2 _ mz).1 tb.2.1 tb.1 mz all ?_
    intro t mt h
    exact (lp _ mz t).mpr ⟨mt,(read _).mpr ⟨(prod.1 _).mpr ⟨_,_,mz,mt,rfl⟩,
      fun n mn => (levels _ mn _ _ mz mt).mpr (h _ mn)⟩⟩
  intro all n mn
  have mw := (tb.2.1.2 _ ((tb.1 _).mpr ⟨_,_,mn,mz,rfl⟩)).1
  refine stronger_trans V.laws pr pos.1 (ml.2 _ mz).1 mw all (agrees_sub V.laws pr ?_)
  intro t mt
  obtain ⟨ty,hit⟩ := (lp _ mz _).mp mt
  exact (levels _ mn _ _ mz ty).mp (((read _).mp hit).2 _ mn)

end
end IU11122
