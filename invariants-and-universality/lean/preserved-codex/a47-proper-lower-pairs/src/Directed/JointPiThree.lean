import Directed.ColumnPiThree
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

def watched (X P : Real M) (e : N M) (σ : Real M → Real M)
    (E : Real M → Prop) (V : Real M) :=
  ∃ Y, Implements (feed X P V) e (bit Y) ∧
    protectedAt X σ (join (fstTape V) Y) ∧ E (join (fstTape V) Y)

theorem watched_coded (p : TLe P X) (e : N M) (h : feePC X σ) (r : Presented X E) :
    ∃ D, Stages X D ∧ ∀ V, PiThree D V ↔ watched X P e σ E V := by
  obtain ⟨D,d,v⟩ := pulled_columns p e h
  have c := Presented.extend (K:=fun V Z => E (join (fstTape V) Z))
    e (feed_scan p) (r.pre (pair_scan X))
  obtain ⟨F,q,t⟩ := third_level c d
  refine ⟨F,q,fun V => ?_⟩
  rw [t]
  constructor
  · rintro ⟨⟨Y,f,g⟩,a⟩
    exact ⟨Y,f,(jointSignal_iff h _).mpr fun i l => a i ((v i V).mpr ⟨Y,f,l⟩),g⟩
  rintro ⟨Y,f,g,a⟩
  refine ⟨⟨Y,f,a⟩,fun i b => ?_⟩
  obtain ⟨Z,w,m⟩ := (v i V).mp b
  rw [show Z = Y from Real.by_bit fun j => (w _ _).mp (f.gives j)] at m
  exact (jointSignal_iff h _).mp g i m

theorem watched_section (ad : AD M) (p : TLe P X) (w : _root_.Edge.Weak (jump X) R)
    (e : N M) (s : MapD σ) (h : feePC X σ) (r : Presented X E)
    (u : law σ (fun Z => ¬ E Z)) (k : N M) :
    Thin (fun V => ∃ Y, Implements (join (join X (join P R)) V) e (bit Y) ∧
      protectedAt X σ (join R Y) ∧ E (join R Y)) k := by
  obtain ⟨D,d,v⟩ := watched_coded p e h r
  have t (j) : Thin (PiThree D) j := by
    apply (global_law ad p e s h (fun z => (presented_region r z).neg) u j).sub
    intro V a
    obtain ⟨Z,f,b,c⟩ := (v V).mp a
    exact ⟨Z,f,b,not_not.mpr c⟩
  apply (strong_section ad w d t k).sub
  intro V a
  apply (v _).mpr
  simpa only [watched,feed,fst_join,snd_join] using a

end Game

end Observation

end Directed
