import InterpolationBilinear1636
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
namespace Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}

theorem small_closed (P : Space s) (u : V.AtMost s.base V.omegaTwo)
    (h : V.sub A P.X) (b : V.AtMost A V.omegaTwo) :
    ∃ Y, Sub P Y ∧ V.sub A Y ∧ V.AtMost Y V.omegaTwo := by
  let r := fun k x y => P.plus x (P.scale k y)
  have d : Equations.Ternary V r := fun a b c => P.dp b (P.ds a c)
  have c : Equations.Closed V s.base P.X r := fun _ m _ _ i j => P.add i (P.smul m j)
  have t : V.sub (join V A (V.singleton P.O)) P.X := by
    intro x a
    rcases (join_iff V _ _ _).mp a with m|m
    · exact h _ m
    obtain rfl := (V.singleton_iff_mem _ _).mp m
    exact P.zero
  obtain ⟨Y,k,j,w,v⟩ := generate d c u t (join_bound (inf_two V) b
    (finite_low (V.finite_single _) (inf_two V)))
  have z : V.mem P.O Y := k _ ((join_iff V _ _ _).mpr (.inr ((V.singleton_iff_mem _ _).mpr rfl)))
  refine ⟨Y,⟨j,z,?_,?_⟩,fun _ m => k _ ((join_iff V _ _ _).mpr (.inl m)),w⟩
  · intro x y a g
    have o := v _ s.one a g
    rwa [show r s.e x y = P.plus x y from congrArg (P.plus x) (P.unit (j _ g))] at o
  intro a x m l
  have o := v _ m z l
  rwa [show r a P.O x = P.scale a x from P.left (P.smul m (j _ l))] at o

theorem span (P : Space s) (A : V.obj) (h : V.sub A P.X) :
    ∃ Y, Sub P Y ∧ V.sub A Y ∧ ∀ U, Sub P U → V.sub A U → V.sub Y U := by
  obtain ⟨Y,r⟩ := V.defineSet P.X (fun x => ∀ U, Sub P U → V.sub A U → V.mem x U)
    (DP.every ((subDP P (DF.here _)).imp ((DP.sub (DF.const _ _) (DF.here _)).imp
      (DP.mem (DF.input _).up (DF.here _)))))
  refine ⟨Y,⟨fun _ a => ((r _).mp a).1,(r _).mpr ⟨P.zero,fun _ q _ => q.2.1⟩,?_,?_⟩,
    fun _ a => (r _).mpr ⟨h _ a,fun _ _ q => q _ a⟩,
    fun _ u i _ a => ((r _).mp a).2 _ u i⟩
  · intro x y a b
    obtain ⟨u,v⟩ := (r _).mp a
    obtain ⟨m,n⟩ := (r _).mp b
    exact (r _).mpr ⟨P.add u m,fun _ g j => g.2.2.1 (v _ g j) (n _ g j)⟩
  intro a x m b
  obtain ⟨u,v⟩ := (r _).mp b
  exact (r _).mpr ⟨P.smul m u,fun _ g j => g.2.2.2 _ _ m (v _ g j)⟩

def subspace (P : Space s) (u : Sub P U) : Space s where
  X := U
  O := P.O
  plus := P.plus
  scale := P.scale
  dp := P.dp
  ds := P.ds
  zero := u.2.1
  add := u.2.2.1
  smul := fun _ _ => u.2.2.2 _ _
  assoc := fun _ _ _ a b c => P.assoc (u.1 _ a) (u.1 _ b) (u.1 _ c)
  comm := fun _ _ a b => P.comm (u.1 _ a) (u.1 _ b)
  right := fun _ a => P.right (u.1 _ a)
  inv := by
    intro x h
    obtain ⟨k,m,t⟩ := s.neg s.one
    have w := P.sum s.one m (u.1 _ h)
    rw [t,P.zs (u.1 _ h),P.unit (u.1 _ h)] at w
    exact ⟨_,u.2.2.2 _ _ m h,w.symm⟩
  unit := fun _ a => P.unit (u.1 _ a)
  prod := fun _ _ _ a b c => P.prod a b (u.1 _ c)
  sum := fun _ _ _ a b c => P.sum a b (u.1 _ c)
  dist := fun _ _ _ a b c => P.dist a (u.1 _ b) (u.1 _ c)

end Interpolation
end Interval
end IU1636.Relative
