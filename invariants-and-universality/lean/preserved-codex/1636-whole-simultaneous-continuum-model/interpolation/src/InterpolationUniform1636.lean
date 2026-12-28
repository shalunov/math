import InterpolationUniqueness1636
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

def IsLinear (P Q : Space s) (r : V.obj) :=
  V.ev r P.O = Q.O ∧
  (∀ x y, V.mem x P.X → V.mem y P.X → V.ev r (P.plus x y) = Q.plus (V.ev r x) (V.ev r y)) ∧
  (∀ a x, V.mem a s.base → V.mem x P.X → V.ev r (P.scale a x) = Q.scale a (V.ev r x))

theorem linDP (P Q : Space s) {c : 𝒳 → V.obj} (d : DF 𝒞 c) :
    DP 𝒞 (fun z => IsLinear P Q (c z)) := by
  unfold IsLinear
  apply DP.both (DP.eq (d.ev (DF.const _ _)) (DF.const _ _))
  apply DP.both
  · apply DP.every; apply DP.every
    exact (DP.mem DF.here1 (DF.const _ _)).imp ((DP.mem (DF.here _) (DF.const _ _)).imp
      (DP.eq (d.up.up.ev (P.dp DF.here1 (DF.here _)))
        (Q.dp (d.up.up.ev DF.here1) (d.up.up.ev (DF.here _)))))
  apply DP.every; apply DP.every
  exact (DP.mem DF.here1 (DF.const _ _)).imp ((DP.mem (DF.here _) (DF.const _ _)).imp
    (DP.eq (d.up.up.ev (P.ds DF.here1 (DF.here _))) (Q.ds DF.here1 (d.up.up.ev (DF.here _)))))

theorem Basis.prescribe (a : Basis P I J f) (d : InternalFn V α)
    (h : ∀ j, V.mem j J → V.mem (α j) Q.X) :
    ∃ r, V.Map r P.X Q.X ∧ Linear P Q (V.ev r) ∧ ∀ j, V.mem j J → V.ev r (V.ev f j) = α j := by
  obtain ⟨g,b,w⟩ := V.func J Q.X α (d (DF.input _)) h
  obtain ⟨r,m,c,t⟩ := a.interpolate (Q:=Q) b
  exact ⟨r,m,c,fun _ k => (t _ k).trans (w _ k)⟩

theorem Basis.uniform (a : Basis P I J f) (d : Binary V γ)
    (h : ∀ x j, V.mem x X → V.mem j J → V.mem (γ x j) Q.X) :
    ∃ F : V.obj → V.obj → V.obj, Binary V F ∧ (∀ x, V.mem x X → Linear P Q (F x)) ∧
      ∀ x j, V.mem x X → V.mem j J → F x (V.ev f j) = γ x j := by
  obtain ⟨W,w⟩ := V.map_space P.X Q.X
  obtain ⟨R,t⟩ := V.defineRel X W (fun x r => IsLinear P Q r ∧
    ∀ j, V.mem j J → V.ev r (V.ev f j) = γ x j)
    ((linDP P Q (DF.here _)).both (DP.every ((DP.mem (DF.here _) (DF.const _ _)).imp
       (DP.eq (DF.here1.ev ((DF.const _ _).ev (DF.here _))) (d DF.here1.up (DF.here _))))))
  obtain ⟨r,m,u⟩ := select t (by
    intro x k
    obtain ⟨q,b,l,e⟩ := a.prescribe (Q:=Q) (α:=γ x) (fun j => d (DF.const _ _) j)
      (fun _ c => h _ _ k c)
    exact ⟨q,(w _).mpr b,⟨l.zero,fun _ _ i j => l.add i j,fun _ _ i j => l.smul i j⟩,e⟩)
  refine ⟨fun x => V.ev (V.ev r x),fun e b => ((DF.const _ _).ev e).ev b,?_,?_⟩
  · intro x k
    dsimp only
    rw [ev_map m k]
    obtain ⟨⟨z,c,l⟩,_⟩ := u _ k
    exact ⟨fun b => (DF.const _ _).ev b,fun _ i => ev_mem ((w _).mp (m.2 _ k).1) i,
      z,fun _ _ => c _ _,fun _ _ => l _ _⟩
  intro x j k l
  dsimp only
  rw [ev_map m k]
  exact (u _ k).2 _ l

end Interpolation
end Interval
end IU1636.Relative
