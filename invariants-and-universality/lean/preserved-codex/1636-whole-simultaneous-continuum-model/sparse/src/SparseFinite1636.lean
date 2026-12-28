import SparseSignal1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}

def Fin (V : ZFCModel.{0}) (X : V.obj) :=
  sep V (V.power X) (FiniteSet V)

theorem fin_iff : V.mem S (Fin V X) ↔ V.sub S X ∧ FiniteSet V S :=
  (sep_iff (DP.finite (DF.input V)) _).trans (and_congr_left fun _ => V.laws.power_spec _ _)

theorem nil (V : ZFCModel.{0}) (X : V.obj) : V.mem V.empty (Fin V X) :=
  fin_iff.mpr ⟨fun _ h => (V.laws.empty_spec _ h).elim,finite_empty V⟩

def parse (P' : Presentation V X) (I y : V.obj) :=
  if FiniteSet V (read P' I y) then read P' I y else V.empty

theorem parseD (P' : Presentation V X) (I : V.obj) : InternalFn V (parse P' I) :=
  fun h => branch (DP.finite (readD P' I h.up)) (readD P' I h) (DF.const _ _)

def chart (P' : Presentation V X) (s : Subsets V P'.K F) : Presentation V (Fin V X) where
  K := domain P' (Base V F)
  put := code P' (Base V F)
  read := parse P' (Base V F)
  low := product_low (cross_spec V _ _) (omegaInf V) (V.refl_bound _)
    (join_bound (omegaInf V) (low s) (product_low (cross_spec V _ _) (omegaInf V) (low s) P'.low))
  encode := codeD _ _
  decode := parseD _ _
  codes := fun _ _ => merge_mem _ _ _ _ _
  typed := by
    intro y _
    unfold parse
    split
    · exact fin_iff.mpr ⟨read_sub _ _ _,by assumption⟩
    exact nil _ _
  left := by
    intro S h
    obtain ⟨a,b⟩ := fin_iff.mp h
    rw [parse,read_eq _ s a b,ite_eq_left b]
  norm := by
    intro Z A α a d _ b
    let q := fromRows P' (low s) a d b
    have u := Signal.branch (ρ:=fun t => FiniteSet V (read P' (Base V F) (α t))) a
      (q.finite_event a) (q.signal a s)
      (β:=fun _ => code P' (Base V F) V.empty) (fun _ _ => constant a _)
    refine u.congr ?_
    intro t _
    dsimp only [parse]
    split <;> rfl

theorem plots (s : Subsets V P'.K F) (a : Family V Z A) :
    (chart P' s).Plot Z A α ↔
      (∀ t, V.mem t Z → V.mem (α t) (Fin V X)) ∧ Nonempty (Listing P' Z A α) := by
  constructor
  · intro h
    let q := fromRows P' (low s) a (α:=fun z => (chart P' s).put (α z))
      (fun t => (chart P' s).encode (h.1 t)) h.2.2
    exact ⟨h.2.1,⟨q.lift h.1 fun _ v => read_eq P' s
      (fin_iff.mp (h.2.1 _ v)).1 (fin_iff.mp (h.2.1 _ v)).2⟩⟩
  rintro ⟨m,⟨q⟩⟩
  exact ⟨q.source,m,q.signal a s⟩
end Sparse
end Interval
end IU1636.Relative
