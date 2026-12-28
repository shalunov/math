import LabelledGuard1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}

theorem accepted_axes {D : Layout Q X Y}
    (sub : V.sub U P.X) (q : Retraction D r) (d : Realizes D γ δ)
    (h : ∀ i j, V.mem i X → V.mem j X → Allows R' Q U r lie i j (δ i j) (δ j i))
    (a : V.mem i D.idx.I) (b : V.mem j D.idx.I) :
    Allows R' Q U r lie i j (γ (V.ev D.f i) (V.ev D.f j)) (γ (V.ev D.f j) (V.ev D.f i)) := by
  rcases D.idx.cases a with ⟨x,m,rfl⟩|⟨y,n,rfl⟩
  · rcases D.idx.cases b with ⟨z,k,rfl⟩|⟨y,n,rfl⟩
    · change Allows R' Q U r lie _ _ (γ (D.gen x) (D.gen z)) (γ (D.gen z) (D.gen x))
      rw [d.table m k,d.table k m]
      obtain ⟨c,t,p,s,v⟩ := h _ _ m k
      exact ⟨c,t,p,fun e => s (D.idx.lin_inj m k e),fun l =>
        ⟨(v l).1,fun e => (v l).2 (D.idx.lin_inj m k e)⟩⟩
    change Allows R' Q U r lie _ _ (γ (D.gen x) (D.val y)) (γ (D.val y) (D.gen x))
    rw [d.killR (D.gen_mem m) n,d.killL n (D.gen_mem m)]
    exact allow_zero sub _ _ q.lin _ _ _
  change Allows R' Q U r lie _ _ (γ (D.val y) (V.ev D.f j)) (γ (V.ev D.f j) (D.val y))
  rw [d.killL n (D.basis.mem b),d.killR (D.basis.mem b) n]
  exact allow_zero sub _ _ q.lin _ _ _

theorem certified {D : Layout Q X Y} (q : Retraction D r)
    (u : Alphabet V.toSets s.base L) (p : ∀ z, V.mem z U ↔ R'.Relator L E z) (k : R'.Clear U)
    (d : Realizes D γ δ)
    (h : ∀ i j, V.mem i X → V.mem j X → Allows R' Q U r lie i j (δ i j) (δ j i)) :
    Legal Q L E lie γ := by
  have t := d.nil q (fun _ _ a b => (h _ _ a b).2.1)
  have sub : V.sub U P.X := fun _ m => Free.relator_mem ((p _).mp m)
  have v {i j} (a : V.mem i D.idx.I) (b : V.mem j D.idx.I) := accepted_axes sub q d h a b
  refine ⟨t,?_,Free.of_tests u t p k (Free.tests_of_basis D.basis.toBasis d.toBilinear sub ?_)⟩
  · intro l
    exact anti_of_basis D.basis.toBasis d.toBilinear
      (fun _ a => ((v a a).2.2.2.2 l).2 rfl) (fun _ _ a b => ((v a b).2.2.2.2 l).1)
  exact ⟨fun _ a => (v a a).2.2.2.1 rfl,fun _ _ a b => (v a b).2.2.1⟩

theorem host {D : Layout Q X Y} (q : Retraction D r)
    (u : Alphabet V.toSets s.base L) (p : ∀ z, V.mem z U ↔ R'.Relator L E z) (k : R'.Clear U)
    (lie : Bool) (a : Binary V δ) :
    ∃ γ, Realizes D γ (guarded R' Q U r lie δ) ∧ Legal Q L E lie γ := by
  have sub : V.sub U P.X := fun _ m => Free.relator_mem ((p _).mp m)
  have h := passes sub R' Q q.lin lie δ
  obtain ⟨γ,d⟩ := D.table (guardedDF R' Q U r lie a) (fun _ _ _ _ => (h _ _).1)
  exact ⟨γ,d,certified q u p k d (fun _ _ _ _ => h _ _)⟩

end Labelled
end Interval
end IU1636.Relative
