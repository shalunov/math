import QuadraticTriple1636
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
namespace Quadratic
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

abbrev Variables (P : Space s) := Layout P V.omega (cross V V.omega V.omega)

structure Free (P : Space s) where
  D : Variables P
  mul : V.obj → V.obj → V.obj
  rows : Realizes D mul (fun i j => D.val (V.ordered i j))

theorem free (s : Scalars V) (d : V.AtMost s.base V.omegaTwo) :
    ∃ P : Space s, V.AtMost P.X V.omegaTwo ∧ Nonempty (Free P) := by
  have v := sub_bound (inf_sub (inf_two V))
  obtain ⟨P,a,⟨D⟩⟩ := layout s d v (cross_low v v)
  obtain ⟨o,c⟩ := D.table (δ:=fun i j => D.val (V.ordered i j))
    (fun x y => D.valDF (x.ordered y)) (fun _ _ x y => D.val_mem (pair_mem x y))
  exact ⟨P,a,⟨D,o,c⟩⟩

namespace Free
variable (F : Free P)
theorem nil : TripleFree P F.mul := by
  obtain ⟨r,t⟩ := retraction F.D
  exact F.rows.nil t (fun _ _ a b => t.val (pair_mem a b))

structure Subst (Q : Space s) (γ : V.obj → V.obj → V.obj) (α : V.obj → V.obj) (r : V.obj) : Prop where
  lin : Linear P Q (V.ev r)
  vars : ∀ ⦃i⦄, V.mem i V.omega → V.ev r (F.D.gen i) = α i
  terms : ∀ ⦃i j⦄, V.mem i V.omega → V.mem j V.omega →
    V.ev r (F.D.val (V.ordered i j)) = γ (α i) (α j)

theorem subst_exists (d : TripleFree Q γ) (t : InternalFn V α) (h : ∀ i, V.mem i V.omega → V.mem (α i) Q.X) :
    ∃ r, F.Subst Q γ α r := by
  obtain ⟨r,u,g,v⟩ := F.D.prescribe (Q:=Q) (β:=fun z => γ (α (π₀ V z)) (α (π₁ V z)))
    t (fun a => d.df (t (fieldDF _ false a)) (t (fieldDF _ true a))) h
    (fun _ a => (d.right (h _ (first a))).into (h _ (second a)))
  refine ⟨r,u,fun _ => g _,?_⟩
  intro i j a b
  rw [v _ (pair_mem a b),π₀_pair,π₁_pair]

variable {F}

theorem Subst.operates (d : TripleFree Q γ) (h : ∀ i, V.mem i V.omega → V.mem (α i) Q.X)
    (c : F.Subst Q γ α r) :
    ∀ ⦃x y⦄, V.mem x P.X → V.mem y P.X → V.ev r (F.mul x y) = γ (V.ev r x) (V.ev r y) := by
  have l : Bilinear P P Q (fun x y => V.ev r (F.mul x y)) :=
    ⟨fun x y => c.lin.df (F.rows.df x y),fun _ w => c.lin.compose (F.rows.left w),
      fun _ w => c.lin.compose (F.rows.right w)⟩
  have v : Bilinear P P Q (fun x y => γ (V.ev r x) (V.ev r y)) :=
    ⟨fun x y => d.df (c.lin.df x) (c.lin.df y),fun _ w => (d.left (c.lin.into w)).compose c.lin,
      fun _ w => (d.right (c.lin.into w)).compose c.lin⟩
  apply F.D.basis.toBasis.ext₂ F.D.basis.toBasis l v
  intro i j a b
  rcases F.D.idx.cases a with ⟨x,m,rfl⟩|⟨z,m,rfl⟩
  · rcases F.D.idx.cases b with ⟨y,n,rfl⟩|⟨w,n,rfl⟩
    · change V.ev r (F.mul (F.D.gen x) (F.D.gen y)) = γ (V.ev r (F.D.gen x)) (V.ev r (F.D.gen y))
      rw [F.rows.table m n,c.terms m n,c.vars m,c.vars n]
    obtain ⟨i,j,t,u,rfl⟩ := (cross_spec _ _ _ _).mp n
    change V.ev r (F.mul (F.D.gen x) (F.D.val _)) = γ (V.ev r (F.D.gen x)) (V.ev r (F.D.val _))
    rw [F.rows.killR (F.D.gen_mem m) n,c.lin.zero,c.terms t u,
      d.zxy (h _ t) (h _ u) (c.lin.into (F.D.gen_mem m))]
  obtain ⟨i,k,t,u,rfl⟩ := (cross_spec _ _ _ _).mp m
  change V.ev r (F.mul (F.D.val _) (V.ev F.D.f j)) = γ (V.ev r (F.D.val _)) (V.ev r (V.ev F.D.f j))
  rw [F.rows.killL m (F.D.basis.mem b),c.lin.zero,c.terms t u,
    d.xyz (h _ t) (h _ u) (c.lin.into (F.D.basis.mem b))]
end Free

end Quadratic
end Interval
end IU1636.Relative
