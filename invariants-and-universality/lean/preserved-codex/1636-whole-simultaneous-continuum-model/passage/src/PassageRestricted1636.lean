import PassageAlong1636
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
namespace Passage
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}
open Signs (turn swap read_swap Alternating)
open Heisenberg (before)
variable {f : V.obj} {W : Signs.Operator C B}
open Signs (Follows)
open Cosets (Restriction)
open Expand (Letters lettersD)
open Stitch (Late)
variable {ρ₀ : Point G → Prop} {p : Restriction ρ₀ H}

def Local (W : Signs.Operator C B) (n : V.N) (X : V.obj) (φ ψ : Point C.H → Point D) :=
  Expand.Prefix C n ψ ∧
  (∀ x, Letters C X n x → W.alt ψ n.next x = φ x) ∧
  ∀ i, i ≤ n → ∀ x y z, Letters C X n x → Letters C X n y → Letters C X n z →
    Triple C n i x y z → ψ z = ψ x * ψ y

variable (C : Cube G V.omega) (L : Cube H V.omega) (p : Restriction (part G X) H)
variable {x y z : Point C.H}

theorem follows (u : Letters C X n x) :
    Follows L C p.toArrow n.next (along C L (cut H) x) x := by
  intro i a
  rw [along_at _ _ _ (cutD H)]
  exact (p.back (u _ (N.lt_next_iff.mp a))).symm

theorem triple (p : Restriction (part G X) H) (s : i ≤ n) (b : Letters C X n x) (c : Letters C X n y) (a : Letters C X n z)
    (t : Triple C n i x y z) :
    Triple L n i (along C L (cut H) x) (along C L (cut H) y) (along C L (cut H) z) := by
  constructor
  · apply p.inj
    rw [p.times,←follows C L p a _ (N.lt_next_iff.mpr s),
      ←follows C L p b _ (N.lt_next_iff.mpr s),←follows C L p c _ (N.lt_next_iff.mpr s),t.1]
  intro j l e
  obtain ⟨v,w⟩ := t.2 j l e
  simp only [along_at _ _ _ (cutD H),←v,←w,and_self]

theorem localize (W : Signs.Operator C B) (S : Signs.Operator L B)
    {φ : Point C.H → Point D} {ψ : Point L.H → Point D}
    (u : Linear C n φ) (d : Internal ψ) (h : Linear L n ψ)
    (e : S.alt ψ n.next = fun x => φ (along L C p.val x)) :
    Local W n X φ (fun y => ψ (along C L (cut H) y)) := by
  refine ⟨?_,?_,fun _ s _ _ _ a b c t => h.2 _ _ _ _ s (triple C L p s a b c t)⟩
  · intro x y t
    apply h.1
    intro i a
    rw [along_at _ _ _ (cutD H),along_at _ _ _ (cutD H),t i a]
  intro x a
  have k : Internal (fun y => ψ (along C L (cut H) y)) :=
    fun v => d (alongD C L _ (cutD H) v)
  have t := Signs.follow L C p.toArrow n.next S W (Closure.idMap D) d k
    (fun x y v => h.1 x _ (fun _ m => (retract C L p v (N.lt_next_iff.mpr m)).symm))
    _ _ (follows C L p a)
  rw [e] at t
  refine t.symm.trans (u.1 _ _ ?_)
  intro i l
  rw [along_at _ _ _ p.df]
  exact (follows C L p a i (N.lt_next_iff.mpr l)).symm

end Passage
end Interval
end IU1636.Relative
