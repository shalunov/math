import IU11122Evaluator

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- A Baire code can also be stored as a subset of internal omega.
The injection is fixed once for all graph arguments. -/
def RealGraphs (V : ZFCModel.{0}) (X C J π R : V.obj) :=
  V.Map π J V.omega ∧ V.InjOn π J ∧ V.Map R X (V.power V.omega) ∧
    ∀ i, V.mem i X → ∀ n a, V.mem n V.omega → V.mem a V.omega →
      (V.atPair (V.app C i) n a ↔
        V.mem (V.app π (V.ordered n a)) (V.app R i))

theorem real_graphs (jp : V.Product V.omega V.omega J)
    (cm : CodeMap V k X J L T W B C) : ∃ π R, RealGraphs V X C J π R := by
  obtain ⟨π,mp,inj⟩ := V.omega_square jp
  obtain ⟨r,hr⟩ := V.relate X (V.power V.omega) (push C (V.env π))
    (fun s => ∃ e, V.atPair (s 2) (s 0) e ∧
      ∀ v, V.mem v (s 1) ↔ ∃ a, V.mem a e ∧ V.atPair (s 3) a v) (by int16410)
  have mc := cm.2.2.1
  obtain ⟨R,mR,sel⟩ := select hr (by
    intro i mi
    have me := (cm.2.1 _).mp (mc.2 i mi).1
    have sub : V.sub (V.app C i) J := by
      intro z mz
      obtain ⟨n,mn,eq⟩ := me.1 _ mz
      exact (jp _).mpr ⟨_,_,mn,(me.2 _ mn).1,eq⟩
    obtain ⟨w,_,hw⟩ := bij_image mp inj sub
    have ww : V.sub w V.omega := by
      intro v mv
      obtain ⟨a,ma,rfl⟩ := (hw _).mp mv
      exact (mp.2 _ (sub _ ma)).1
    refine ⟨_,(V.laws.power_spec _ _).mpr ww,_,(mc.2 _ mi).2,fun v => (hw _).trans ?_⟩
    exact ⟨fun ⟨a,ma,eq⟩ => ⟨a,ma,eq ▸ (mp.2 _ (sub _ ma)).2⟩,
      fun ⟨a,ma,h⟩ => ⟨a,ma,map_at mp h⟩⟩)
  refine ⟨π,R,mp,inj,mR,?_⟩
  intro i mi n a mn ma
  obtain ⟨e,ee,he⟩ := sel _ mi
  change V.atPair C i e at ee
  rw [map_at mc ee]
  have mj := (jp _).mpr ⟨n,a,mn,ma,rfl⟩
  constructor
  · exact fun t => (he _).mpr ⟨_,t,(mp.2 _ mj).2⟩
  intro mv
  obtain ⟨z,mz,ez⟩ := (he _).mp mv
  have eq := inj _ _ (pair_domain mp ez).1 mj (map_at mp ez)
  rw [eq] at mz
  exact mz


variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem read_real_graph (jp : V.Product V.omega V.omega J) (mc : V.Map C X B)
    (rg : RealGraphs V X C J f r) (mi : V.mem i X) :
    ∀ n a, (𝓔).mem n (𝓔).omega → (𝓔).mem a (𝓔).omega →
      ((𝓔).atPair ((𝓔).app (ι C) (ι i)) n a ↔
        (𝓔).mem ((𝓔).app (ι f) ((𝓔).ordered n a)) ((𝓔).app (ι r) (ι i))) := by
  intro n a mn ma
  obtain ⟨n',hn,rfl⟩ := (old_members P gen V.omega _).mp mn
  obtain ⟨a',ha,rfl⟩ := (old_members P gen V.omega _).mp ma
  have eq : ι (V.ordered n' a') = (𝓔).ordered (ι n') (ι a') := old_ordered P gen _ _
  rw [← eq,check_app P gen mc mi,check_app P gen rg.2.2.1 mi,
    check_app P gen rg.1 ((jp _).mpr ⟨n',a',hn,ha,rfl⟩)]
  exact (old_edge P gen _ _ _).trans ((rg.2.2.2 i mi n' a' hn ha).trans (old_iff P gen _ _).symm)

end
end IU11122
