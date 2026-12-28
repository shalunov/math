import ExpansionIdentities1636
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
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

structure Algebra (V : ZFCModel.{0}) (K A B e L E X o : V.obj)
    (μ : V.obj → V.obj → V.obj → V.obj) : Prop where
  alphabet : Alphabet V.toSets K L
  df : Equations.Ternary V μ
  closed : Equations.Closed V L X μ
  mem : V.mem o X
  laws : Laws V.toSets K A B e X o μ
  eqs : Equations.Satisfies V L E X o μ

theorem symbol_mul (s : Alphabet V.toSets K L) : V.mem V.empty L := (s _).mpr (.inl rfl)

theorem Algebra.prod (h : Algebra V K A B e L E X o μ) : OnSet V X (μ V.empty) :=
  h.closed _ (symbol_mul h.alphabet)

theorem Algebra.assoc (h : Algebra V K A B e L E X o μ) : Assoc V X (μ V.empty) :=
  fun _ _ _ p q t => h.laws.2.2.2.2.2.2.2.1 _ _ _ p q t

theorem Algebra.zero (h : Algebra V K A B e L E X o μ) : Zero V X (μ V.empty) o := by
  obtain ⟨a,_,z,_,i,l,r,_⟩ := h.laws
  have k := h.mem
  have neg := h.closed V.two ((h.alphabet _).mpr (.inr (.inr (.inl rfl))))
  have idemp (y) (p : V.mem y X) (b : y = μ V.one y y) : y = o := by
    calc
      y = μ V.one y o := (z _ p).symm
      _ = μ V.one y (μ V.one y (μ V.two y y)) := by rw [i _ p]
      _ = μ V.one (μ V.one y y) (μ V.two y y) := (a _ _ _ p p (neg p p)).symm
      _ = μ V.one y (μ V.two y y) := by rw [←b]
      _ = o := i _ p
  refine ⟨k,fun x hx => ⟨idemp _ (h.prod k hx) ?_,idemp _ (h.prod hx k) ?_⟩⟩
  · have t := r _ _ _ k k hx
    rw [z _ k] at t
    exact t
  have t := l _ _ _ hx k k
  rw [z _ k] at t
  exact t

theorem Algebra.power (h : Algebra V K A B e L E X o μ) (g : Ground V.toSets K A B e)
    (m : ∀ x, V.mem x Y → V.Map x I X) (z : V.mem (silent V I o) Y)
    (c : Equations.Closed V L Y (powers V I μ)) :
    Algebra V K A B e L E Y (silent V I o) (powers V I μ) := by
  have r : ReflectsOps V K L X o Y (silent V I o) I μ (powers V I μ) (fun i x => V.ev x i) :=
    ⟨h.alphabet,c,z,fun _ _ i x => ev_mem (m _ x) i,fun _ i => silent_at h.mem i,
      fun _ k _ _ i l x y => powerVal (binary h.df k) (h.closed k l) (m _ x) (m _ y) i,
      fun _ _ x y t => ev_ext (m _ x) (m _ y) t⟩
  exact ⟨h.alphabet,internal h.df I,c,z,reflect r g h.laws,
    Equations.subpower m (fun _ t => r.atZero t)
      (fun _ l _ _ x y _ t => r.slot t l x y) h.eqs⟩

end Expansion
end Interval
end IU1636.Relative
