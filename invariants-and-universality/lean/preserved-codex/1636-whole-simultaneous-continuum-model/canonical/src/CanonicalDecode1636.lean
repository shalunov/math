import CanonicalTables1636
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
namespace Canonical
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
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}
open Discrete (Total Bundle Placed Accepts)
open Operation (AddAt)
open Summands (Into)
open Values (Linear)
open Signs (Alternating)
variable {S₁ T₁ N₁ W₁ F₁ B₁ J₁ Θ Z₀ X₀ X₁ Y₁ F₀ : V.obj}
variable {r₁ : Realization (G:=G) P₁} {r₂ : Realization (G:=D) R}
variable {φ : Point C.H → Point D}

variable (C : Cube G V.omega) (P : Presentation V G.carrier) (n : V.N)

def slot (x : V.obj) (i : V.N) :=
  if i ≤ n then Point.read G (P.read (V.ev x i.val)) else 1

theorem slotD {x : 𝒳 → V.obj} {i : 𝒳 → V.N} (u : DF 𝒞 x) (v : DN 𝒞 i) :
    DG 𝒞 (fun z => slot P n (x z) (i z)) :=
  Profiles.branchDG (DP.leN v.up (DN.const _ _))
    (DG.read (P.decode (u.ev v))) (DG.const _ _)

def decode (x : V.obj) := assemble C (slot P n x)

theorem decodeD {x : 𝒳 → V.obj} (a : DF 𝒞 x) :
    DG 𝒞 (fun z => decode C P n (x z)) :=
  assembleD C (φ:=fun z => slot P n (x z)) (fun _ {_ _ _} i => slotD _ _ (DF.const _ _) i)
    (fun i => slotD _ _ a.up.up i)

theorem coordinate (x : V.obj) (i : V.N) : atN C (decode C P n x) i = slot P n x i :=
  at_assemble C (φ:=slot P n x) (fun j => slotD P n (DF.const _ _) j) i

theorem at_decode {i : V.N} (a : i ≤ n) (m : V.Map x n.next.val X) :
    atN C (decode C P n x) i = Point.read G (P.read (V.app x i.val)) := by
  rw [coordinate,slot,ite_eq_left a,ev_map m (N.lt_next_iff.mpr a)]

theorem belongs {i : V.N} (a : i ≤ n) (m : V.Map x n.next.val X) {u : Point G}
    (v : V.app x i.val = P.put u.v) :
    atN C (decode C P n x) i = u := by
  rw [at_decode _ _ _ a m,v,P.left _ u.mem,Point.read_v]

theorem sample {E₀ : V.obj} (r : Realization (G:=G) P)
    (u : Family V Z E₀) (k : V.Map f Z B)
    (m : ∀ t, V.mem t B → V.Map t n.next.val r.R)
    (o : ∀ i, V.mem i n.next.val → Bits V.toSets Z E₀ P.K (fun t => V.app (V.app f t) i)) :
    Sample (chart C P) Z E₀ (fun t => decode C P n (V.ev f t)) := by
  apply samples (fun t => (decodeD C P n ((DF.const _ _).ev t)).val)
  intro i
  simp only [coordinate,slot]
  by_cases j : i ≤ n
  · simp only [ite_eq_left j]
    have b : V.mem i.val n.next.val := N.lt_next_iff.mpr j
    apply Law.read
    have h (t) (g : V.mem t Z) : V.ev (V.ev f t) i.val = V.app (V.app f t) i.val := by
      rw [ev_map k g,ev_map (m _ (k.2 _ g).1) b]
    refine P.decoded u (fun t => ((DF.const _ f).ev t).ev (DF.const _ _))
      (fun t g => r.std.2.1 _ (ev_mem (m _ (ev_mem k g)) b)) ?_
    intro y w
    obtain ⟨L,p,z⟩ := o i.val b y w
    exact ⟨L,p,fun t g => by dsimp only;rw [h t g];exact z _ g⟩
  simp only [ite_eq_right j]
  exact P.const u G.unit_mem

end Canonical
end Interval
end IU1636.Relative
