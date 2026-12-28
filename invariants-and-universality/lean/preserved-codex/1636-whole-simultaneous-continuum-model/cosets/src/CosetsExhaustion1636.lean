import CosetsLifts1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Cosets
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic

theorem series (P : V.obj → Point G → Prop)
    (d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → V.obj} {v : 𝒳 → Point G},
      DF 𝒞 u → DG 𝒞 v → DP 𝒞 (fun t => P (u t) (v t))) :
    ∃ U, V.Map U V.omega (V.power G.carrier) ∧
    ∀ n : V.N, part G (V.ev U n.val) = P n.val := by
  obtain ⟨R,r⟩ := V.defineRel V.omega (V.power G.carrier)
    (fun i A => ∀ x, part G A x ↔ P i x) (by
      apply IU16410.DP.allG
      exact (DP.mem (DG.read (G:=G) (DF.here _)).val DF.here1).iff (d DF.here2 (DG.read (DF.here _))))
  obtain ⟨U,m,e⟩ := select r (fun i _ => by
    obtain ⟨A,b,t⟩ := Definable.code (B':=P i) (fun a => d (DF.const _ _) a)
    exact ⟨A,(V.laws.power_spec _ _).mpr b,by rw [t];intro x;exact Iff.rfl⟩)
  exact ⟨U,m,fun n => by rw [ev_map m n.nat];exact funext fun x => propext (e _ n.nat x)⟩

structure Exhaustion (K : Point G → Prop) (A B : V.obj) : Prop where
  groups : V.Map A V.omega (V.power G.carrier)
  bases : V.Map B V.omega (V.power G.carrier)
  stages : ∀ n : V.N, Stage K (part G (V.ev A n.val)) (part G (V.ev B n.val))
  inc : ∀ n : V.N, Included (part G (V.ev A n.val)) (part G (V.ev A n.next.val))
  covers : ∀ x, ∃ n : V.N, part G (V.ev A n.val) x

theorem Exhaustion.mono (h : Exhaustion K' A B) (u : i' ≤ j') :
    Included (part G (V.ev A i'.val)) (part G (V.ev A j'.val)) := by
  intro x a
  obtain ⟨d,rfl⟩ := N.gap u
  refine N.ind (P:=fun n => V.mem x.v (V.ev A (i'+n).val)) (by expo1636) ?_ ?_ d
  · rw [add_zero]
    exact a
  intro n t
  rw [N.addS]
  exact h.inc _ x t

theorem Central.stages (h : Central K') : ∃ A B, Exhaustion K' A B := by
  obtain ⟨H,_,⟨q⟩⟩ := h.normal.quotient
  obtain ⟨U,J,_,_,e,l,w⟩ := cyclic_exhaustion (q.swap h.small)
  obtain ⟨A,m,r⟩ := series (fun i x => part H (V.ev U i) (q.val x))
    (fun a b => DP.mem (q.df b).val ((DF.const _ _).ev a))
  obtain ⟨B,n,s⟩ := series (fun i => q.lift (V.ev J i))
    (fun a b => (DP.mem (q.df b).val ((DF.const _ _).ev a)).both
      (IU16410.DP.eqG (q.lift_df (q.df b)) b))
  refine ⟨A,B,m,n,?_,?_,?_⟩
  · intro i
    rw [r i,s i]
    exact q.stage h.sub (e i).1 (e i).2
  · intro i
    rw [r i,r i.next]
    exact fun _ b => l i _ b
  intro x
  obtain ⟨i,t⟩ := w (q.val x)
  exact ⟨i,by rw [r i];exact t⟩
end Cosets
end Interval
end IU1636.Relative
