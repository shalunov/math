import CanonicalInputs1636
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
open FiniteForm (Axis Word Form Aligned)
variable {J₂ : Engine O} {A₂ : Cube J₂.C.H V.omega}
variable {r₀ : Realization (G:=O.group) O.P} {r₃ : Realization (G:=J₂.C.H) J₂.space}

def read (R : Presentation V D.carrier) (f x : V.obj) :=
  Point.read D (R.read (V.ev f x))

theorem readD (R : Presentation V D.carrier) (f : V.obj) :
    InternalFn V (fun x => (read R f x).v) :=
  fun a => (DG.read (R.decode ((DF.const _ _).ev a))).val

theorem at_read (r : Realization (G:=D) R) (m : V.Map f B r.R) (u : V.mem x B) :
    R.put (read R f x).v = V.app f x := by
  obtain ⟨z,e⟩ := r.along (m.2 _ u).1
  rw [read,ev_map m u,←e,R.left _ z.mem,Point.read_v]

theorem as_form (a : Axes V.toSets N X M) (h : ∀ i, V.mem i N → Axis V U X M i)
    (r : Realization (G:=D) R) (s : Separate V.toSets N X M r.R r.M f) :
    Form U X M N (read R f) ∧
      ∀ x, Word V U X N x → R.put (read R f x).v = V.app f x := by
  obtain ⟨B,b,m,l⟩ := s
  have u (x) (t : Word V U X N x) := (b x).mpr ((args a h).mp t)
  refine ⟨?_,fun x t => at_read r m (u x t)⟩
  intro i j x y z t q p e
  apply Point.ext
  apply R.injective (Point.mem _) (Point.mem _)
  rw [←r.times,at_read r m (u x t),at_read r m (u y q),at_read r m (u z p)]
  exact l i j x y z (u x t) (u y q) (u z p) (aligned a j t q p e)

theorem maps (a : Axes V.toSets n.next.val X M)
    (L : Values.Label J₂.U.H X M n.next.val) (r : Realization (G:=J₂.C.H) J₂.space) :
    ∃ B h, Bundle V.toSets n.next.val X B ∧ Placed V.toSets n.next.val X M B r.R r.M h ∧
    ∀ i, V.mem i n.next.val → ∀ x, V.mem x (V.app X i) →
      V.app h (V.ordered i x) = J₂.space.put (Values.imageAt J₂.C n L i x).v := by
  obtain ⟨B,b⟩ := Discrete.bundle a.1
  obtain ⟨h,m,f⟩ := V.func B r.R
    (fun z => J₂.space.put (Values.imageAt J₂.C n L (π₀ V z) (π₁ V z)).v)
    (J₂.space.encode (Values.imageD J₂.C n L (fieldDF V false (DF.input V))
      (fieldDF V true (DF.input V))).val) (fun _ _ => (r.domain _).mpr ⟨_,Point.mem _,rfl⟩)
  have e (i) (j : V.mem i n.next.val) (x) (t : V.mem x (V.app X i)) :
      V.app h (V.ordered i x) = J₂.space.put (Values.imageAt J₂.C n L i x).v := by
    have z := Discrete.cell b j t
    rw [←ev_map m z,f _ z,π₀_pair,π₁_pair]
  refine ⟨B,h,b,⟨m,?_⟩,e⟩
  intro i j x y α β
  have v (x) (t : V.mem x (V.app X i)) : V.mem x (V.ev X i) := by rwa [a.1.eq j]
  have u := v x α
  have w := v y β
  have z := ev_mem (table a j) (pair_mem u w)
  rw [at_mul a j u w,a.1.eq j] at z
  rw [e i j x α,e i j y β,e i j _ z]
  constructor
  · intro eq
    exact Values.image_inj J₂.C n L j u w
      (Point.ext (J₂.space.injective (Point.mem _) (Point.mem _) eq))
  rw [←at_mul a j u w,Values.image_mul J₂.C n L j u w,r.times]

end Canonical
end Interval
end IU1636.Relative
