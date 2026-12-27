import SignedModuleLaws1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S A f m L σ τ d x : M.obj} (G : GroupCode M)

/-- A guest supplied with just its actual signed scalar action. -/
structure RealNormed (s : ScalarSystem M) (S A f m τ d : M.obj) : Prop where
  abelian : Abelian G
  norm : CutNorm G s.Q s.R s.f d
  definite : Definite G s.Q d
  action : Action G S τ
  laws : ScalarLaws G (positiveCode (0 : MagnitudeCut s)) S f m
    (positiveCode (1 : MagnitudeCut s)) τ
  homogeneous : ∀ a x, M.mem a S → M.mem x G.carrier →
    M.app d (joinVal M τ a x) = joinVal M s.g (M.app A a) (M.app d x)

theorem RealLine.pos_add (o : RealLine s S f m L) (a b : MagnitudeCut s) :
    joinVal M f (positiveCode a) (positiveCode b) = positiveCode (a+b) :=
  (o.add.2 _ _ _ _ _ _ (positive_rep a) (positive_rep b)).equal (positive_rep _) (by grind)

theorem RealLine.pos_mul (o : RealLine s S f m L) (a b : MagnitudeCut s) :
    joinVal M m (positiveCode a) (positiveCode b) = positiveCode (a*b) :=
  (o.mul.2 _ _ _ _ _ _ (positive_rep a) (positive_rep b)).equal (positive_rep _) (by grind)

theorem RealLine.restrict (o : RealLine s S f m L) (u : RealNormed G s S A f m τ d) :
    ∃ σ, Action G s.R σ ∧ SignedAction G s.Q s.R S σ τ := by
  obtain ⟨V,p⟩ := M.cartesian s.R G.carrier
  obtain ⟨_,r⟩ := M.relate V G.carrier (push M.empty (M.env τ))
    (fun v => ∃ a x b, v 0 = M.ordered a x ∧ b = M.ordered (v 2) a ∧ Mult M (v 3) b x (v 1))
    (by unfold Mult; sets16410)
  change M.Rel V G.carrier _ (fun z y => ∃ a x b, z = M.ordered a x ∧
    b = M.ordered M.empty a ∧ Mult M τ b x y) at r
  have pos {i} (h : M.mem i s.R) := (positive_rep (⟨i,h⟩ : MagnitudeCut s)).mem o.signed
  obtain ⟨σ,k,w⟩ := ZFCModel.select r (fun z hz => by
    obtain ⟨a,y,ha,hy,rfl⟩ := (p _).mp hz
    exact ⟨_,u.action.mem G (pos ha) hy,a,y,_,rfl,rfl,(u.action.read G (pos ha) hy).mpr rfl⟩)
  have read (a y) (ha : M.mem a s.R) (hy : M.mem y G.carrier) :
      joinVal M τ (M.ordered M.empty a) y = joinVal M σ a y := by
    obtain ⟨_,_,_,j,rfl,h⟩ := w _ (prod_hit p ha hy)
    obtain ⟨rfl,rfl⟩ := ordered_inj j
    exact (u.action.read G (pos ha) hy).mp h
  refine ⟨σ,⟨V,p,k⟩,u.action,read,?_⟩
  intro a y ha nz hy
  let v : MagnitudeCut s := ⟨a,ha⟩
  have n : Parts (M.ordered M.one a) (0 : MagnitudeCut s) v :=
    .inr ⟨rfl,rfl,fun e => nz (congrArg MagnitudeCut.obj e)⟩
  have eq := (o.add.2 _ _ _ _ _ _ n.rep (positive_rep v)).equal
    (positive_rep (0 : MagnitudeCut s)) (by grind)
  have b := u.laws.add _ _ _ (n.mem o.signed) (pos ha) hy
  change joinVal M τ (joinVal M f (M.ordered M.one a) (positiveCode v)) y =
    G.prod (joinVal M τ (M.ordered M.one a) y) (joinVal M τ (M.ordered M.empty a) y) at b
  rw [eq,u.laws.zero _ hy,read _ _ ha hy] at b
  have t := (show Action G s.R σ from ⟨V,p,k⟩).mem G ha hy
  exact group_cancel G (u.action.mem G (n.mem o.signed) hy) (inverse_mem G t) t
    (b.symm.trans (G.inv_law _ t).1.symm)

end IU1796.History
