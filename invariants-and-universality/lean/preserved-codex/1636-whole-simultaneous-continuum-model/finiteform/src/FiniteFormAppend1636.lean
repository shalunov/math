import FiniteFormWords1636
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
namespace FiniteForm
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}

def plug (V : ZFCModel.{0}) (i t a : V.obj) :=
  vec V (V.succ i) (fun j => if j=i then a else V.ev t j)

theorem plug_entry (i t a : V.obj) :
    InternalFn V (fun j => if j=i then a else V.ev t j) :=
  fun j => branch (DP.eq j.up (DF.const _ _)) (DF.const _ _) ((DF.const _ t).ev j)

theorem plugD {i t a : 𝒳 → V.obj} (_h : DF 𝒞 i) (p : DF 𝒞 t) (q : DF 𝒞 a)
    (u : ∀ x, i x = k) :
    DF 𝒞 (fun x => plug V (i x) (t x) (a x)) := by
  simp only [u,plug]
  exact vectorsDF (φ:=fun x j => if j=k then a x else V.ev (t x) j)
    (fun _ => plug_entry _ _ _) (branch (DP.eq (DF.here _).up (DF.const _ _))
      q.up.up (p.up.up.ev (DF.here _)))

theorem plug_map (t : V.Map x i U) (a : V.mem y U) : V.Map (plug V i x y) (V.succ i) U := by
  refine vector (plug_entry i x y) ?_
  intro j h
  split
  · exact a
  rename_i e
  exact ev_mem t (((V.mem_succ _ _).mp h).resolve_right e)

theorem before (t : V.Map x n.val U) (a : V.mem y U) (h : V.mem i n.val) :
    V.ev (plug V n.val x y) i = V.ev x i := by
  have b : i ≠ n.val := fun e => (lt_irrefl n) (show V.mem n.val n.val from e ▸ h)
  have j := (V.mem_succ _ _).mpr (.inl h)
  rw [ev_map (plug_map t a) j,plug,value (plug_entry n.val x y) j,ite_eq_right b]

theorem last (t : V.Map x n.val U) (a : V.mem y U) :
    V.ev (plug V n.val x y) n.val = y := by
  rw [ev_map (plug_map t a) n.lt_next,plug,value (plug_entry n.val x y) (show V.mem n.val (V.succ n.val) from n.lt_next),ite_eq_left rfl]

theorem append (t : Word V U X n.val x) (a : V.mem y (V.ev X n.val))
    (b : V.sub (V.ev X n.val) U) : Word V U X n.next.val (plug V n.val x y) := by
  refine ⟨plug_map t.1 (b _ a),?_⟩
  intro i h
  rcases (V.mem_succ _ _).mp h with l|rfl
  · rw [before t.1 (b _ a) l]
    exact t.2 _ l
  rw [last t.1 (b _ a)]
  exact a

end FiniteForm
end Interval
end IU1636.Relative
