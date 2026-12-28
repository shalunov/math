import ChartsRows1636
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
namespace Charts
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}

namespace Presentation
variable (P' : Presentation V X) (small : V.AtMost I V.omega)
  (space : ∀ x, V.mem x Y ↔ V.Map x I X)

def array (small : V.AtMost I V.omega) (space : ∀ x, V.mem x Y ↔ V.Map x I X) : Presentation V Y where
  K := cross V I P'.K
  put := P'.rowbits I
  read := P'.rows I
  low := product_low (cross_spec V _ _) (omegaInf V) small P'.low
  encode := P'.rowDF I
  decode := P'.rowsD I
  codes := fun _ _ => P'.row_mem _ _
  typed := fun _ _ => (space _).mpr (P'.maps _ _)
  left := by
    intro x h
    have p := (space x).mp h
    apply ev_ext (P'.maps _ _) p
    intro i a
    rw [P'.at_row a,P'.row_column a p,P'.left _ (ev_mem p a)]
  norm := by
    intro Z A α a d _ h
    apply P'.row_signal (α:=fun z => P'.rows I (α z))
    intro i b
    have u := columns P' (fun _ l => l) b a d h
    exact plot_congr _ u (fun t => (P'.rowsD I (d t)).ev (DF.const _ i))
      fun _ _ => (P'.at_row b _).symm

theorem project (a : Family V Z A) (h : (P'.array small space).Plot Z A α) (b : V.mem i I) :
    P'.Plot Z A (fun t => V.ev (α t) i) := by
  have u := columns P' (fun _ l => l) b a (α:=fun z => P'.rowbits I (α z))
    (fun t => P'.rowDF I (h.1 t)) h.2.2
  refine plot_congr _ u (fun t => (h.1 t).ev (DF.const _ i)) ?_
  intro t ht
  have p := (space _).mp (h.2.1 t ht)
  rw [P'.row_column b p,P'.left _ (ev_mem p b)]

theorem assemble (d : InternalFn V α) (h : ∀ t, V.mem t Z → V.Map (α t) I X)
    (r : ∀ i, V.mem i I → P'.Plot Z A (fun t => V.ev (α t) i)) :
    (P'.array small space).Plot Z A α :=
  ⟨d,fun _ a => (space _).mpr (h _ a),P'.row_signal r⟩
end Presentation
end Charts
end Interval
end IU1636.Relative
