import IU11122FiniteGraphWindows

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

theorem joint_obs (sig : Sigma V.toSets S β) (jp : V.Product V.omega V.omega J)
    (mc : V.Map C S K) (md : V.Map D S A)
    (ty : ∀ x, V.mem x S → V.Map (V.app C x) V.omega V.omega ∧ V.Map (V.app D x) J V.two)
    (oc : ∀ i v, V.mem i V.omega → V.mem v V.omega →
      Observed V S β (fun x => V.atPair (V.app C x) i v))
    (od : ∀ i v, V.mem i J → V.mem v V.two →
      Observed V S β (fun x => V.atPair (V.app D x) i v))
    (inp : Inputs V J Y) (op : JointOpen V V.omega J Y a) :
    Observed V S β (fun x => V.mem (V.ordered (V.app C x) (V.app D x)) a) := by
  obtain ⟨T,tp⟩ := V.cartesian J V.two
  have zero := V.laws.infinity.1.1
  have j₀ := (jp _).mpr ⟨_,_,zero,zero,rfl⟩
  have cj := V.omega_square jp
  have ct := pair_count tp cj (sub_bound (M := V) (show V.sub V.two V.omega from by
    intro v mv
    rcases (two_iff V.laws _).mp mv with rfl|rfl
    · exact zero
    exact (1 : N V).num))
  have ej : Enumerated V J := onto_of_small cj ⟨_,j₀⟩
  have et : Enumerated V T := onto_of_small ct
    ⟨_,(tp _).mpr ⟨_,_,j₀,(two_iff V.laws _).mpr (.inl rfl),rfl⟩⟩
  obtain ⟨P,cp,hp⟩ := finite_alphabet cj
  obtain ⟨R,cr,hr⟩ := finite_alphabet ct
  have ep : Enumerated V P := onto_of_small cp ⟨_,(hp _).mpr (finite_zero V _)⟩
  have er : Enumerated V R := onto_of_small cr ⟨_,(hr _).mpr (finite_zero V _)⟩
  have win := obs_window_union sig ep er
    (fun d m => obs_window sig mc jp ej ((hp _).mp m).1 oc)
    (fun u m => obs_window sig md tp et ((hr _).mp m).1 od) Y a
  refine obs_congr win ?_
  intro x mx
  obtain ⟨me,mf⟩ := ty x mx
  constructor
  · rintro ⟨d,_,u,_,safe,c,w⟩
    exact safe _ _ _ ((inp _).mpr ⟨_,_,rfl,me,mf⟩) rfl
      ((window_iff mc mx).mp c) ((window_iff md mx).mp w)
  intro hit
  obtain ⟨d,u,fd,fu,yes⟩ := op.2 _ _ _ hit rfl
  obtain ⟨p,fp,sp,ad⟩ := finite_window jp me fd
  obtain ⟨r,fr,sr,au⟩ := finite_window tp mf fu
  exact ⟨_,(hp _).mpr fp,_,(hr _).mpr fr,
    fun y e f my eq sub sub' => yes y e f my eq (ad _ sub) (au _ sub'),
    (window_iff mc mx).mpr sp,(window_iff md mx).mpr sr⟩

theorem joint_input_graph (sig : Sigma V.toSets S β) (jp : V.Product V.omega V.omega J)
    (bc : BaireCodes V S β π H U F K C) (pw : ProjectedWords V S β M T J A D)
    (bp : BorelProduct V J Y b) :
    ∃ W, Meas V.toSets S β Y b W ∧
      ∀ x, V.mem x S → V.app W x = V.ordered (V.app C x) (V.app D x) := by
  obtain ⟨r,rel⟩ := V.relate S Y (push C (V.env D))
    (fun s => ∃ e f, V.atPair (s 2) (s 0) e ∧ V.atPair (s 3) (s 0) f ∧
      s 1 = V.ordered e f) (by int16410)
  obtain ⟨W,mw,read⟩ := select rel (by
    intro x mx
    exact ⟨_,(bp.1 _).mpr ⟨_,_,rfl,bc.map x mx,pw.map x mx⟩,
      _,_,(bc.graph.2 _ mx).2,(pw.graph.2 _ mx).2,rfl⟩)
  have eq (x) (mx : V.mem x S) : V.app W x = V.ordered (V.app C x) (V.app D x) := by
    obtain ⟨e,f,a,b,h⟩ := read x mx
    change V.atPair C x e at a
    change V.atPair D x f at b
    rw [map_at bc.graph a,map_at pw.graph b]
    exact h
  refine ⟨W,measurable_generated bp.2 sig mw ?_,eq⟩
  intro a op
  obtain ⟨s,ms,obs⟩ := joint_obs sig jp bc.graph pw.graph
    (fun x mx => ⟨bc.map x mx,pw.map x mx⟩) bc.obs pw.obs bp.1 op
  have sub := (V.laws.power_spec _ _).mp (sig.1 s ms)
  refine ⟨s,ms,fun x => ?_⟩
  by_cases mx : V.mem x S
  · rw [eq x mx]
    exact (obs x mx).trans (and_iff_right mx).symm
  exact iff_of_false (fun m => mx (sub x m)) (fun m => mx m.1)

theorem chain_meas (mf : Meas V.toSets X b Y c f) (mg : Meas V.toSets Y c Z β g) :
    ∃ h, Meas V.toSets X b Z β h ∧ ∀ i, V.mem i X → V.app h i = V.app g (V.app f i) := by
  obtain ⟨h,mh,read⟩ := compose_internal mf.1 mg.1
  refine ⟨h,⟨mh,?_⟩,read⟩
  intro a ma
  obtain ⟨u,mu,pu⟩ := mg.2 _ ma
  obtain ⟨v,mv,pv⟩ := mf.2 _ mu
  refine ⟨v,mv,fun x => (pv x).trans (and_congr_right fun mx => ?_)⟩
  rw [read x mx]
  exact (pu _).trans (and_iff_right (mf.1.2 _ mx).1)

end
end IU11122
