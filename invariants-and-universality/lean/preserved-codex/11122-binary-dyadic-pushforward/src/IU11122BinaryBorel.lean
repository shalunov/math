import IU11122BinaryValue

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

def BinaryStage (V : ZFCModel.{0}) (d ω nul q n u : V.obj) :=
  ∃ f, Path2 V ω nul nul u f ∧ DyadHit V d f n q

theorem dBinaryStage (V : ZFCModel.{0}) (d ω nul q n u : Nat) :
    V.D (fun z => BinaryStage V (z d) (z ω) (z nul) (z q) (z n) (z u)) := by
  unfold BinaryStage
  apply D.some
  apply D.both <;> first | apply dPath2 | apply dDyadHit

theorem stage_iff (hd : Dyadic V d) (hf : BinaryRun V u f) (n : N V) :
    BinaryStage V d V.omega V.empty q n.val u ↔
    LessQ V q (plusQ (digitNum hf n) (hd.width n)) := by
  constructor
  · rintro ⟨g,hg,k⟩
    rw [(prefix_iff hf hg n).mp (fun _ _ => Iff.rfl)]
    exact (hit_iff hd hg n).mp k
  exact fun l => ⟨f,hf,(hit_iff hd hf n).mpr l⟩

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem stage_local (hd : Dyadic V d) (q : V.obj) (mn : V.mem n V.omega) :
    ∃ e, Local V j x e ∧ ∀ u, V.mem u e ↔ V.mem u x ∧ BinaryStage V d V.omega V.empty q n u := by
  obtain ⟨e,he⟩ := V.cut x (push d (push V.omega (push V.empty (push q (V.env n)))))
    (fun z => BinaryStage V (z 1) (z 2) (z 3) (z 4) (z 5) (z 0))
    (dBinaryStage V 1 2 3 4 5 0)
  obtain ⟨s,ps⟩ := V.cartesian V.one n
  refine ⟨e,⟨fun _ m => ((he _).mp m).1,s,branch_fin fair mn ps,?_⟩,he⟩
  intro u v mu mv agree
  have match2 : Match2 V u v n := by
    intro i mi
    have p := agree _ V.one ((ps _).mpr ⟨_,_,(one_iff V.laws _).mpr rfl,mi,rfl⟩)
    exact ⟨fun ⟨_,h,k⟩ => ⟨_,rfl,p.mp (h ▸ k)⟩,fun ⟨_,h,k⟩ => ⟨_,rfl,p.mpr (h ▸ k)⟩⟩
  obtain ⟨f,hf⟩ := binary_run V u
  obtain ⟨g,hg⟩ := binary_run V v
  let i : N V := ⟨n,mn⟩
  rw [he u,he v,and_iff_right mu,and_iff_right mv]
  exact (stage_iff hd hf i).trans (by rw [(prefix_iff hf hg i).mp match2]; exact (stage_iff hd hg i).symm)

theorem binary_ray (ev : BinaryEval V x d S F) (q : V.obj) :
    Observed V x b (fun u => V.mem q (V.app F u)) := by
  let rel : GroundRelation V := fun s n u => BinaryStage V (s 0) (s 1) (s 2) (s 3) n u
  have dr : InternallyCodedRelation V rel :=
    fun idx n u => dBinaryStage V (idx 0) (idx 1) (idx 2) (idx 3) n u
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  refine obs_congr (obs_some alg.2.1 (enumerate_nat V) dr
    (push d (push V.omega (push V.empty (V.env q)))) ?_) ?_
  · intro n mn
    obtain ⟨e,le,h⟩ := stage_local fair ev.dy q mn
    exact ⟨e,local_event alg le,fun u mu => (h u).trans (and_iff_right mu)⟩
  intro u mu
  obtain ⟨f,hf,lim⟩ := ev.reads _ mu
  refine Iff.trans ?_ (lim q).symm
  exact exists_congr fun n => and_congr_right fun mn =>
    (stage_iff ev.dy hf ⟨n,mn⟩).trans (hit_iff ev.dy hf ⟨n,mn⟩).symm

theorem binary_meas (ev : BinaryEval V x d S F) (rc : Rays V S c) :
    Meas V.toSets x b S c F :=
  ray_meas fair.2.2.1.1 rc ev.graph (binary_ray fair ev)

theorem binary_push (ev : BinaryEval V x d S F) (rc : Rays V S c) :
    ∃ ν, Probability V.toSets S c ν ∧ PushLaw V x b μ c F ν :=
  push_probability fair.2.2.2.1 rc.1 (binary_meas fair ev rc)

end
end IU11122
