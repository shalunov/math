import Directed.DetectionLaw
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}
variable {ρ : Real M → Real M → Prop}
variable {φ ψ : Real M → Real M}

def runReport (e : N M) (φ ψ : Real M → Real M) (V Z : Real M) :=
  ∃ Y, LeastPredecessor.Internal.Runs e (φ V) Y ∧ Z = ψ (join V Y)

theorem runD (e : N M) (a : RV A x) (b : RV A y) :
    D A (fun z => LeastPredecessor.Internal.Runs e (x z) (y z)) := by
  unfold LeastPredecessor.Internal.Runs Implements
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let i := (Num.norm (IU823FO.V.last A)).up
  let j := Num.norm (IU823FO.V.last A.up)
  apply IU823FO.D.iff _ ((bitD b.up.up i).eq j)
  apply IU823FO.D.exN
  let t := Num.norm (IU823FO.V.last A.up.up)
  exact (validD a.up.up.up t).and (Finite.rowD t (Num.const _) i.up j.up)

theorem runReportD (e : N M) (p : MapD φ) (q : MapD ψ) : BiRegion M (runReport e φ ψ) := by
  intro Γ A _ _ x y
  apply IU823FO.D.exR
  let t := RV.view (IU823FO.V.last A)
  exact (runD e (p x.up) t).and ((y.up.v.eq (q (x.up.join t)).v).congr fun _ => ⟨Real.ext,congrArg Real.v⟩)

theorem runReport_unique (p : runReport e φ ψ V X) (q : runReport e φ ψ V Y) : X = Y := by
  obtain ⟨R,a,rfl⟩ := p
  obtain ⟨T,b,rfl⟩ := q
  rw [show R = T from Real.by_bit fun i => (a _ _).mp (b.gives i)]

theorem check_panel {Y₁ : N M → Real M} (y : LeastPredecessor.Internal.Digits X Y₁)
    (h : Computes (bit X) f) : Check (bit X) (fun i => Shift.panel (f i) (Y₁ i)) := by
  have u : Computes (bit X) (fun i => Cyl (Y₁ i) (lo (f i))) :=
    Computes.tab (r:=fun i => bit (Y₁ i)) h.left (y.get ident.left ident.right)
  exact (Check.lt u h.right.left).both (Check.eq (h.right.look u) (kon 0)).neg

def probeAt (e : N M) (φ ψ : Real M → Real M) (a b : Fn M) (j t : N M) (V : Real M) :=
  ∃ w, w < t ∧ a (lo w) ≤ t ∧ b (lo (hi j)) ≤ t ∧
    writes e (φ V) (lo w) (plus j (b (lo (hi j)))) (sample (hi w)) ∧
    Shift.panel (hi j) (ψ (join V (sample (hi w))))

end Game

end Observation

end Directed
