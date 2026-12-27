import IU11122DyadicAtoms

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

def DyadicPoint (V : ZFCModel.{0}) (x b μ S c F ν : V.obj) (a D : N V) :=
  ∃ z u e, V.mem z S ∧ Principal V (plusQ a D) z ∧ V.mem u x ∧ V.app F u = z ∧
    V.mem (V.singleton z) c ∧ V.mem e b ∧ Pre V.toSets x F (V.singleton z) e ∧
    V.app μ e = V.empty ∧ V.app ν (V.singleton z) = V.empty

theorem dyadic_point (fair : FairProduct V.toSets V.one j x b μ)
    (ev : BinaryEval V x d S F) (rc : Rays V S c) (law : PushLaw V x b μ c F ν)
    (n a : N V) (le : a ≤ ev.dy.width n) :
    DyadicPoint V x b μ S c F ν a (ev.dy.width n) := by
  have ex : ∃ u, V.mem u x ∧ Principal V (plusQ a (ev.dy.width n)) (V.app F u) := by
    rcases le.eq_or_lt with eq|l
    · obtain ⟨_,v,_,_,nv,_,_,endpt⟩ := extreme_codes fair ev
      have pv := ((endpt v nv.1).2).mpr rfl
      exact ⟨v,nv.1,principal_equal N.one_pos (ev.dy.pos n) (by rw [one_mul,mul_one,eq]) pv⟩
    obtain ⟨u,cu,_⟩ := tail_exists fair ev.dy n a l false
    exact ⟨u,cu.1,(canonical_class ev cu.1 n a).mpr (.inl cu)⟩
  obtain ⟨u,mu,h⟩ := ex
  have mz := (ev.graph.2 _ mu).1
  have ms := signed_singleton ev.signed rc mz
  obtain ⟨e,me,pre⟩ := (binary_meas fair ev rc).2 _ ms
  have nul := dyadic_fiber_null fair ev me pre n a h
  exact ⟨_,u,e,mz,h,mu,rfl,ms,me,pre,nul,(law _ _ ms me pre).trans nul⟩

/-- All carriers and all events are internal to this V. The pushforward
is on the signed rational-ray sigma algebra. Its values on dyadic
intervals are cuts in the original nonnegative probability language. -/
structure BinaryPushforward (V : ZFCModel.{0}) (j x b μ d S c F ν : V.obj) : Prop where
  product : FairProduct V.toSets V.one j x b μ
  eval : BinaryEval V x d S F
  rays : Rays V S c
  measurable : Meas V.toSets x b S c F
  prob : Probability V.toSets S c ν
  push : PushLaw V x b μ c F ν
  unit : ∀ u, V.mem u x → (∀ p, LessQ V p (plusQ 0 1) → V.mem p (V.app F u)) ∧
    (∀ p, V.mem p (V.app F u) → LessQ V p (plusQ 1 1))
  paths : ∀ u, V.mem u x → NullPath V x b μ u
  extremes : Extremes V x b μ F
  shared : ∀ n a : N V, a+1 < eval.dy.width n → SharedBoundary V x b μ F n a (eval.dy.width n)
  cells : ∀ n a : N V, a < eval.dy.width n → CellLaw V j x b μ S c F ν n a (eval.dy.width n)
  points : ∀ n a : N V, a ≤ eval.dy.width n → DyadicPoint V x b μ S c F ν a (eval.dy.width n)
  cumulative : ∀ n a : N V, a ≤ eval.dy.width n →
    ∃ e t, V.mem e c ∧ ClosedLower V S a.val (eval.dy.width n).val e ∧
      V.mem t b ∧ Pre V.toSets x F e t ∧ V.app ν e = V.app μ t ∧ Weight a (eval.dy.width n) (V.app ν e)

/-- Works with any choice of the actual singleton product, signed
carrier, signed Borel algebra and dyadic doubling map. -/
theorem binary_on_product (fair : FairProduct V.toSets V.one j x b μ)
    (hd : Dyadic V d) (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rc : Rays V S c) :
    ∃ F ν, BinaryPushforward V j x b μ d S c F ν := by
  obtain ⟨F,ev⟩ := build_binary hd hs x
  obtain ⟨ν,pr,law⟩ := binary_push fair ev rc
  refine ⟨F,ν,fair,ev,rc,binary_meas fair ev rc,pr,law,?_,fun _ mu =>
    ⟨mu,branch_null fair hd mu⟩,extreme_codes fair ev,boundary_codes fair ev,
    dyadic_cell_law fair ev rc law,dyadic_point fair ev rc law,dyadic_cumulative fair ev rc pr law⟩
  intro u mu
  obtain ⟨_,hf,lim⟩ := ev.reads _ mu
  exact binary_unit hd hf lim

/-- Binary dyadic distribution of the literal one-row fair product. -/
theorem binary_dyadic_pushforward (V : ZFCModel.{0}) :
    ∃ j x b μ d S c F ν, BinaryPushforward V j x b μ d S c F ν := by
  obtain ⟨j,x,b,μ,fair⟩ := IU11121.ProductSpace.fair_product V V.one
  obtain ⟨d,hd⟩ := make_dyadic V
  obtain ⟨_,_,hi,_,_⟩ := make_interval V
  obtain ⟨S,hs⟩ := signed_space hi
  obtain ⟨c,rc⟩ := signed_borel V S
  obtain ⟨F,ν,h⟩ := binary_on_product fair hd hs rc
  exact ⟨j,x,b,μ,d,S,c,F,ν,h⟩

end
end IU11122
