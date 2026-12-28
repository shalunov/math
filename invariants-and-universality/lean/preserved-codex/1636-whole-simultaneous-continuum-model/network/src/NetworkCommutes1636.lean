import NetworkEmbed1636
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
namespace Network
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
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}

namespace Machine
variable (D : Machine V A b) (R : Records D.T D.C D.P S U X M b s d p)

theorem commutes (j : V.mem a A) (u : Args V U X b s a x)
    (e : ∀ i, V.mem i (size V b a).next.val →
      V.ev y i = (D.embed R (src V s a i) (V.ev x i)).v) :
    D.out a y = D.embed R (V.ev d a) (op V p a x) := by
  apply D.B.ext
  intro w h
  rw [D.out_at _ _ h,D.embed_at R _ _ h]
  obtain ⟨K,l,f⟩ := R.link a w j h
  have g : D.value a y w = FiniteForm.run D.C D.T.t (feed D.C K x) (size V b a) := by
    apply FiniteForm.congr
    intro i v
    have t : V.mem i.val (size V b a).next.val := N.lt_next_iff.mpr v
    rw [row,at_assemble D.C (D.cells _ _ _),cell,e _ t,Point.read_v,
      D.embed_at R _ _ (child_mem D.P j i.nat h),label,f _ t,FiniteForm.read_feed]
  rw [g,label,←l.2.2 _ u,Point.read_v]

theorem multilinear (j : V.mem a A) (l : V.mem i (size V b a).next.val)
    (h : Point.read D.B.H (V.ev z i) = Point.read D.B.H (V.ev x i) * Point.read D.B.H (V.ev y i))
    (k : ∀ r, V.mem r (size V b a).next.val → r ≠ i →
      V.ev x r = V.ev y r ∧ V.ev x r = V.ev z r) :
    D.out a z = D.out a x * D.out a y := by
  let m : V.N := ⟨i,V.omega_ord.1 _ (size V b a).next.nat _ l⟩
  apply D.B.ext
  intro w t
  rw [D.B.times t,D.out_at _ _ t,D.out_at _ _ t,D.out_at _ _ t]
  apply FiniteForm.linear D.C D.T.t _ m _ _ _ (N.lt_next_iff.mp l)
  constructor
  · simp only [row,at_assemble D.C (D.cells _ _ _),cell,m,h,D.B.times (child_mem D.P j m.nat t)]
  intro r e v
  obtain ⟨s,q⟩ := k r.val (N.lt_next_iff.mpr e) (fun u => v (N.ext u))
  simp only [row,at_assemble D.C (D.cells _ _ _),cell,←s,←q,and_self]
end Machine

end Network
end Interval
end IU1636.Relative
