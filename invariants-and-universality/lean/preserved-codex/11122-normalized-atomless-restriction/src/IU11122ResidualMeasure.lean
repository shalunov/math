import IU11122AtomEvents

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
open IU11121.Forcing (Intersection intersection cap_event)
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B R g f h u v w x y z p q r s t a b m : V.obj}
variable {A D E J K L M H I P Q : N V}

/-- The unnormalized graph on c. Its total may be zero. -/
structure ResidualLaw (V : ZFCModel.{0}) (S c η B R g : V.obj) : Prop where
  atoms : ∀ z, V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty
  small : V.AtMost B V.omega
  measurable : V.mem B c
  diff : Diff V.toSets S B R
  rest : V.mem R c
  graph : ∃ T, (∀ u, V.mem u T ↔ Cut V.toSets u) ∧ V.Map g c T
  value : ∀ a, V.mem a c → ∃ t, V.mem t c ∧ Intersection V.toSets a R t ∧ V.app g a = V.app η t
  cut : ∀ a, V.mem a c → Cut V.toSets (V.app g a)
  empty : V.app g V.empty = V.empty
  total : V.app g S = V.app η R
  bound : ∀ a, V.mem a c → V.sub (V.app g a) (V.app η R)
  add : ∀ a b t, V.mem a c → V.mem b c → Disjoint V.toSets a b → UnionOf V.toSets a b t →
    Add V.toSets (V.app g a) (V.app g b) (V.app g t)
  cont : ∀ f a, V.Map f V.omega c → Inc V.toSets f → UnionSeq V.toSets f a →
    ∀ q, V.mem q (V.app g a) ↔ ∃ n, V.mem n V.omega ∧ V.mem q (V.app g (V.app f n))
  single : Atomless V.toSets S g
  zero : V.app η R = V.empty → ∀ a, V.mem a c → V.app g a = V.empty

theorem residual_measure (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η) :
    ∃ B R g, ResidualLaw V S c η B R g := by
  obtain ⟨B,R,atoms,small,mb,diff,mr⟩ := point_atom_events hs rc pr
  obtain ⟨h,mh,cap⟩ := event_intersections pr.1 mr
  obtain ⟨T,cuts⟩ := all_cuts V
  obtain ⟨_,mη⟩ := pr.2.1
  have toCuts : V.Map η c T := ⟨mη.1,fun a ma =>
    ⟨(cuts _).mpr (pr.2.2.1 a ma),(mη.2 _ ma).2⟩⟩
  obtain ⟨g,mg,read⟩ := compose_internal mh toCuts
  have bound (a) (ma : V.mem a c) : V.sub (V.app g a) (V.app η R) := by
    rw [read a ma]
    exact measure_mono pr (mh.2 _ ma).1 mr (fun y my => ((cap a ma y).mp my).2)
  refine ⟨B,R,g,atoms,small,mb,diff,mr,⟨_,cuts,mg⟩,
    fun a ma => ⟨_,(mh.2 _ ma).1,cap a ma,read a ma⟩,
    fun a ma => (cuts _).mp (mg.2 _ ma).1,?_,?_,bound,?_,?_,?_,?_⟩
  · have em : V.mem V.empty c := pr.1.2.2.1 _ _ _ mb mb
      (fun y => iff_of_false (V.laws.empty_spec _) (fun k => k.2 k.1))
    have eq : V.app h V.empty = V.empty := V.laws.ext _ _ fun y =>
      (cap _ em y).trans (iff_of_false (fun k => V.laws.empty_spec _ k.1) (V.laws.empty_spec _))
    rw [read _ em,eq,pr.2.2.2.1]
  · have eq : V.app h S = R := V.laws.ext _ _ fun y => (cap _ pr.1.2.1 y).trans
      ⟨And.right,fun my => ⟨((diff _).mp my).1,my⟩⟩
    rw [read _ pr.1.2.1,eq]
  · intro a b t ma mb' dis un
    obtain ⟨u,mu,hu⟩ := prefix_event_pair pr.1 ma mb'
    have eq : u = t := V.laws.ext _ _ fun y => (hu y).trans (un y).symm
    subst u
    rw [read a ma,read b mb',read t mu]
    apply pr.2.2.2.2.2.1 _ _ _ (mh.2 _ ma).1 (mh.2 _ mb').1
    · exact fun y i j => dis y ((cap _ ma y).mp i).1 ((cap _ mb' y).mp j).1
    intro y
    rw [cap _ mu y,un y,cap _ ma y,cap _ mb' y]
    tauto
  · intro f a mf inc un q
    have ma := pr.1.2.2.2 _ _ mf un
    obtain ⟨k,mk,ik,uk,eq⟩ := intersection_chain mh cap mf inc un ma
    rw [read _ ma,pr.2.2.2.2.2.2 _ _ mk ik uk q]
    exact exists_congr fun n => and_congr_right fun mn => by
      rw [eq _ mn,read _ (mf.2 _ mn).1]
  · intro z mz
    have ms := signed_singleton hs rc mz
    rw [read _ ms]
    by_cases az : V.mem z B
    · have eq : V.app h (V.singleton z) = V.empty := by
        apply V.laws.ext
        intro y
        rw [cap _ ms y,Forcing.singleton_iff V.laws z y,diff y]
        exact iff_of_false (fun k => k.2.2 (k.1.symm ▸ az)) (V.laws.empty_spec _)
      rw [eq,pr.2.2.2.1]
    have zero : V.app η (V.singleton z) = V.empty :=
      Classical.byContradiction fun ne => az ((atoms z).mpr ⟨mz,ne⟩)
    apply empty_bound (V := V)
    intro y my
    have le := measure_mono pr (mh.2 _ ms).1 ms (fun w mw => ((cap _ ms w).mp mw).1)
    exact zero ▸ le _ my
  intro zero a ma
  exact empty_bound (V := V) fun y my => zero ▸ bound a ma y my

end
end IU11122
