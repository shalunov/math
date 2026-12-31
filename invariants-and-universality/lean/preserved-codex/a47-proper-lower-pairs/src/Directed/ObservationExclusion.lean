import Directed.ProtectionTransfer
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

theorem protected_ac (ad : AD M) (s : Sampler μ) (p : TLe P X)
    (c : TLe C X) (u : TLe U X) (a : ∀ R, ¬OpenAt U 0 R → priceAt μ R C)
    (h : feePC X (experiment μ)) (g : ¬OpenAt U 0 R) (w : _root_.Edge.Weak (jump X) R)
    (r : Region M E) (v : law (μ R) E) (e k : N M) :
    Thin (fun V => ∃ Z, Implements (join (join X (join P R)) V) e (bit Z) ∧
      protectedAt X (experiment μ) (join R Z) ∧ ¬E Z) k := by
  have t := transfer_protection ad s p c u a h g w e (S k)
  have z := price_decidable (a R g) (c.trans (join_l X (join P R)))
    ((join_r _ _).trans (join_r _ _))
  apply (t.either (fiber_law ad e (σ:=μ R) (fun x => s (RV.const _) x) z r v (S k))).sub
  rintro V ⟨Z,b,y,m⟩
  exact or_iff_not_imp_left.mpr fun j => ⟨Z,b,not_not.mp j Z b y,m⟩

theorem no_singular (ad : AD M) (s : Sampler μ) (p : TLe P X)
    (c : TLe C X) (u : TLe U X) (a : ∀ R, ¬OpenAt U 0 R → priceAt μ R C)
    (h : feePC X (experiment μ)) (g : ¬OpenAt U 0 R) (w : _root_.Edge.Weak (jump X) R)
    (v : law (μ R) (event M I)) : ¬singularMass X P R μ I := by
  rintro ⟨e,k,z⟩
  exact z (protected_ac ad s p c u a h g w (eventD M I) v e k)

/-- The cutoff includes the prices for the joint test and all the
conditional price charts. It is fixed before precision and program. -/
theorem exclude_bad {K L : Real M → M.obj} (ad : AD M)
    (field : DegreeMap K) (v : doubleBound L) (a : imageLaw K P)
    (e : ∀ x y, L x = degree y → J x = K y) (s : Sampler μ) (F : Obs M) :
    ∃ B, ¬Positive (badRoot J F P B μ) := by
  obtain ⟨B,t⟩ := strong_roots ad field v a e
  obtain ⟨Z,h⟩ := global_fees (experimentD s)
  obtain ⟨T,q⟩ := price_charts ad s
  refine ⟨join B (join P (join Z T)),?_⟩
  rintro ⟨k,b⟩
  obtain ⟨U,C,u,c,d,m⟩ := q k
  apply b
  apply d.sub
  rintro R ⟨X,l,f,_,I,y,_,z⟩
  have p := (join_r _ _).trans l
  have r := (join_r _ _).trans p
  have j := (join_r _ _).trans r
  exact byContradiction fun g => no_singular ad s ((join_l _ _).trans p) (c.trans j) (u.trans j) m
    (h X ((join_l _ _).trans r)) g (t X ((join_l _ _).trans l) R f) y z

end Game

end Observation

end Directed
