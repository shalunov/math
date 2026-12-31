import Directed.ReportProbe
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

def leak (X : Real M) (σ : Real M → Real M) (E : Real M → Prop)
    (ρ : Real M → Real M → Prop) (V : Real M) :=
  ∃ Z, ρ V Z ∧ protectedAt X σ Z ∧ ¬ E Z

theorem leakR (d : BiRegion M ρ) (s : MapD σ) (X : Real M) (r : Region M E) :
    Region M (leak X σ E ρ) := by
  intro Γ A _ x
  apply IU823FO.D.exR
  let z := RV.view (IU823FO.V.last A)
  exact (d x.up z).and ((protectedR s X z).and (r z).neg)

theorem detected_law (ad : AD M) (e : N M) (h : Scan X φ) (g : Scan X ψ)
    (p : MapD φ) (q : MapD ψ) (s : MapD σ) (c : feePC X σ)
    (r : Region M E) (u : law σ E) (k : N M) :
    Thin (leak X σ E (runReport e φ ψ)) k := by
  obtain ⟨_,a⟩ := runReport_probe e h g p q
  exact detect_protected ad a (leakR a.graph s X r) s c u (fun _ => id) k

theorem fiber_law (ad : AD M) (e : N M) (s : MapD σ) (c : feePC X σ)
    (r : Region M E) (u : law σ E) (k : N M) :
    Thin (fun V => ∃ Z, Implements (join X V) e (bit Z) ∧ protectedAt X σ Z ∧ ¬ E Z) k := by
  apply (detected_law ad e ((Scan.fixed (TLe.refl X)).pair (Scan.self X)) (Scan.second X)
    (fun v => (RV.const _).join v) (fun z => sndD z) s c r u k).sub
  rintro V ⟨Z,h,t,a⟩
  exact ⟨Z,⟨Z,h,(snd_join _ _).symm⟩,t,a⟩

def feed (X P V : Real M) := join (join X (join P (fstTape V))) (sndTape V)
def viewPair (V : Real M) := join (fstTape (fstTape V)) (sndTape V)
theorem feedD (X P : Real M) : MapD (feed X P) :=
  fun x => ((RV.const X).join ((RV.const P).join (fstD x))).join (sndD x)
theorem feed_scan (p : TLe P X) : Scan X (feed X P) :=
  ((Scan.fixed (TLe.refl X)).pair ((Scan.fixed p).pair (Scan.first X))).pair (Scan.second X)
theorem pair_scan (X : Real M) : Scan X viewPair :=
  ((Scan.first X).after (Scan.first X)).pair (Scan.second X)
theorem pair_map (M : Model.{u}) : MapD (viewPair (M:=M)) :=
  fun x => (fstD (fstD x)).join (sndD x)

theorem global_law (ad : AD M) (p : TLe P X) (e : N M) (s : MapD σ) (c : feePC X σ)
    (r : Region M E) (u : law σ E) (k : N M) :
    Thin (fun V => ∃ Z, Implements (feed X P V) e (bit Z) ∧
      protectedAt X σ (join (fstTape V) Z) ∧ ¬ E (join (fstTape V) Z)) k := by
  apply (detected_law ad e (feed_scan p) (pair_scan X) (feedD _ _) (pair_map _) s c r u k).sub
  rintro V ⟨Z,h,t,a⟩
  exact ⟨_,⟨Z,h,by rw [viewPair,fst_join,snd_join]⟩,t,a⟩

end Game

end Observation

end Directed
