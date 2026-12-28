import CanonicalDecode1636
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
  (r : Realization (G:=G) P) (s : Realization (G:=D) R)

theorem triple {i : V.N} (a : i ≤ n)
    (m : V.Map x n.next.val r.R) (l : V.Map y n.next.val r.R) (u : V.Map z n.next.val r.R)
    (h : AddAt V.toSets n.next.val i.val x y z r.M) :
    FiniteForm.Triple C n i (decode C P n x) (decode C P n y) (decode C P n z) := by
  constructor
  · have j : V.mem i.val n.next.val := N.lt_next_iff.mpr a
    obtain ⟨v,e⟩ := r.along (m.2 _ j).1
    obtain ⟨w,t⟩ := r.along (l.2 _ j).1
    have b : V.app z i.val = P.put (v*w).v := by rw [h.1,←e,←t,r.times]
    rw [belongs C P n a u b,belongs C P n a m e.symm,belongs C P n a l t.symm]
  intro j b e
  obtain ⟨v,g⟩ := h.2 j.val (N.lt_next_iff.mpr b) (fun t => e (N.ext t))
  rw [at_decode _ _ _ b m,at_decode _ _ _ b l,at_decode _ _ _ b u,←v,←g]
  exact ⟨rfl,rfl⟩

def Encodes (R : Presentation V D.carrier) (φ : Point C.H → Point D) (w : V.obj) :=
  ∀ x, V.Map x n.next.val r.R → V.app w x = R.put (φ (decode C P n x)).v

theorem joint {φ : Point C.H → Point D} (d : Internal φ) (l : Linear C n φ)
    (u : Regular (chart C P) R φ) :
    ∃ w, Joint V.toSets n.next.val r.R r.M P.K s.R s.M R.K w ∧ Encodes C P n r R φ w := by
  obtain ⟨B,b⟩ := V.map_space n.next.val r.R
  obtain ⟨w,m,e⟩ := V.func B s.R (fun x => R.put (φ (decode C P n x)).v)
    (R.encode (d (decodeD C P n (DF.input V))).val)
    (fun x _ => (s.domain _).mpr ⟨_,Point.mem _,rfl⟩)
  have v : Encodes C P n r R φ w :=
    fun x t => (ev_map m ((b _).mpr t)).symm.trans (e _ ((b _).mpr t))
  refine ⟨w,⟨B,b,m,?_,?_⟩,v⟩
  · intro i j x y z p q r' a
    let k : V.N := ⟨i,V.omega_ord.1 _ n.next.nat _ j⟩
    have h : k ≤ n := N.lt_next_iff.mp j
    rw [v _ ((b _).mp p),v _ ((b _).mp q),v _ ((b _).mp r'),s.times,
      l.2 _ _ _ _ h (triple C P n r h ((b _).mp p) ((b _).mp q) ((b _).mp r') a)]
  intro Z E f σ k o i t
  have j := Discrete.family σ
  obtain ⟨L,p,g⟩ := (u j (sample C P n r j k (fun _ => (b _).mp) o)).2.2 i t
  refine ⟨L,p,fun x h => ?_⟩
  dsimp only
  rw [v _ ((b _).mp (k.2 _ h).1),←ev_map k h]
  exact g _ h

end Canonical
end Interval
end IU1636.Relative
