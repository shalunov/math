import InterpolationProduct1636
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

theorem Linear.kernel (l : Linear P Q α) :
    ∃ U, Sub P U ∧ ∀ x, V.mem x P.X → (V.mem x U ↔ α x = Q.O) := by
  obtain ⟨U,k⟩ := V.defineSet P.X (fun x => α x = Q.O) (DP.eq (l.df (DF.input _)) (DF.const _ _))
  refine ⟨U,⟨fun _ a => ((k _).mp a).1,(k _).mpr ⟨P.zero,l.zero⟩,?_,?_⟩,
    fun x a => (k _).trans (and_iff_right a)⟩
  · intro x y a b
    obtain ⟨u,v⟩ := (k _).mp a
    obtain ⟨m,n⟩ := (k _).mp b
    exact (k _).mpr ⟨P.add u m,by rw [l.add u m,v,n,Q.right Q.zero]⟩
  intro a x h b
  obtain ⟨u,v⟩ := (k _).mp b
  exact (k _).mpr ⟨P.smul h u,by rw [l.smul h u,v,Q.sz h]⟩

def dot (s : Scalars V) (i j : V.obj) := if j = i then s.e else s.z
theorem dotDF (s : Scalars V) : Binary V (dot s) := by
  intro _ _ _ _ a b
  exact branch (DP.eq b.up a.up) (DF.const _ _) (DF.const _ _)

theorem dot_mem (s : Scalars V) (i j : V.obj) : V.mem (dot s i j) s.base := by
  unfold dot
  split
  · exact s.one
  exact s.zero

def axis (s : Scalars V) (I i : V.obj) := vec V I (dot s i)
theorem axisDF (s : Scalars V) (I : V.obj) : InternalFn V (axis s I) := by
  intro _ _ u a
  exact vectorsDF (φ:=fun z => dot s (u z)) (fun _ => fun b => dotDF s (DF.const _ _) b)
    (dotDF s a.up.up (DF.here _))

theorem axis_mem (s : Scalars V) (I i : V.obj) : V.Map (axis s I i) I s.base :=
  vector (fun a => dotDF s (DF.const _ _) a) fun _ _ => dot_mem s _ _

theorem axis_read (s : Scalars V) (i : V.obj) (a : V.mem j I) : V.ev (axis s I i) j = dot s i j :=
  read (fun b => dotDF s (DF.const _ _) b) (fun _ _ => dot_mem s _ _) a

structure Axes (P : Space s) (I f : V.obj) : Prop extends Basis P I I f where
  maps : ∀ ⦃x⦄, V.mem x P.X → V.Map x I s.base
  coord : ∀ ⦃i⦄, V.mem i I → Linear P (line s) (fun x => V.ev x i)
  axes : ∀ ⦃i⦄, V.mem i I → V.ev f i = axis s I i

theorem Axes.entry (u : Axes P I f) (a : V.mem i I) (b : V.mem j I) :
    V.ev (V.ev f i) j = dot s i j := by rw [u.axes a,axis_read s _ b]

theorem axes (s : Scalars V) (d : V.AtMost s.base V.omegaTwo) (l : V.AtMost I V.omegaTwo)
    (o : V.Ordinal I) :
    ∃ (P : Space s) (f : V.obj), V.AtMost P.X V.omegaTwo ∧ Axes P I f := by
  obtain ⟨T,r,t⟩ := product_space (line s) I
  obtain ⟨A,w,k⟩ := image_family (axisDF s I) I
  have a : V.sub A T.X := by
    intro x h
    obtain ⟨i,_,rfl⟩ := (w _).mp h
    exact (r _).mpr (axis_mem s I i)
  obtain ⟨Y,u,b,m⟩ := span T A a
  obtain ⟨Z,v,j,c⟩ := small_closed T d a (IU16410.ZFCModel.trans k l)
  let P := subspace T u
  have low : V.AtMost P.X V.omegaTwo := IU16410.ZFCModel.trans (sub_bound (m _ v j)) c
  obtain ⟨f,p,q⟩ := V.func I P.X _ (axisDF s I (DF.input V))
    (fun i h => b _ ((w _).mpr ⟨i,h,rfl⟩))
  have e (i) (h : V.mem i I) : Linear P (line s) (fun x => V.ev x i) :=
    ⟨(t i h).df,fun _ z => (t i h).into (u.1 _ z),(t i h).zero,
      fun _ _ x y => (t i h).add (u.1 _ x) (u.1 _ y),fun _ _ x y => (t i h).smul x (u.1 _ y)⟩
  refine ⟨P,f,low,⟨⟨o,p,fun _ h => h,?_,?_⟩,fun _ h => (r _).mp (u.1 _ h),
    fun _ h => e _ h,fun _ h => q _ h⟩⟩
  · intro i h
    obtain ⟨U,z,g⟩ := (e _ h).kernel
    refine ⟨U,z,?_,?_⟩
    · intro j n
      have y := o.1 _ h _ n
      apply (g _ (ev_mem p y)).mpr
      change V.ev (V.ev f j) i = s.z
      rw [q _ y,axis_read _ _ h,dot,ite_eq_right (show i ≠ j by rintro rfl; exact IU16410.not_self V _ n)]
    intro h'
    have n : V.ev (V.ev f i) i = s.z := (g _ (ev_mem p h)).mp h'
    rw [q _ h,axis_read _ _ h,dot,ite_eq_left rfl] at n
    exact s.ok.2.2.2.2.1 n.symm
  intro U h z
  apply m U ⟨fun _ n => u.1 _ (h.1 _ n),h.2⟩
  intro x n
  obtain ⟨i,y,rfl⟩ := (w _).mp n
  rw [←q _ y]
  exact z _ y

end Interpolation
end Interval
end IU1636.Relative
