import ResidueOperation1636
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
namespace Residue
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
variable {B' : Box G} {E' : Box D} {R : Presentation V D.carrier}
variable {w : Bilinear G G D} {V₁ V₂ : GroupCode V} {W : Bilinear V₁ V₂ E'.H}

def read (G : GroupCode V) (f : V.obj) (x : Point H) :=
  Point.read G (V.ev f x.v)
theorem readD {p : 𝒳 → V.obj} {x : 𝒳 → Point H} (a : DF 𝒞 p) (d : DG 𝒞 x) :
    DG 𝒞 (fun z => read G (p z) (x z)) :=
  DG.read (a.ev d.val)

def Axis (G H : GroupCode V) (n : V.N) (f : V.obj) :=
  (∀ x y : Point H, read G f (x*y) = read G f x * read G f y) ∧
  (∀ x : Point H, power (read G f x) n = 1) ∧
  ∀ x : Point H, read G f x = 1 ↔ multiples H n x

theorem axisD (G H : GroupCode V) {i : 𝒳 → V.N} {p : 𝒳 → V.obj}
    (e : DN 𝒞 i) (a : DF 𝒞 p) : DP 𝒞 (fun z => Axis G H (i z) (p z)) := by
  unfold Axis multiples
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (readD a.up.up ((DG.read DF.here1).mul (DG.read (DF.here _))))
      ((readD a.up.up (DG.read DF.here1)).mul (readD a.up.up (DG.read (DF.here _))))
  apply DP.both
  · apply IU16410.DP.allG
    exact IU16410.DP.eqG (internal_power (readD a.up (DG.read (DF.here _))) e.up) (DG.const _ _)
  apply IU16410.DP.allG
  apply DP.iff (IU16410.DP.eqG (readD a.up (DG.read (DF.here _))) (DG.const _ _))
  apply IU16410.DP.exG
  exact IU16410.DP.eqG (internal_power (DG.read (DF.here _)) e.up.up) (DG.read DF.here1)

theorem code (q : Arrow H G) (t : ∀ x, power (q.val x) n' = 1)
    (k : ∀ x, q.val x = 1 ↔ multiples H n' x) :
    ∃ f, V.Map f H.carrier G.carrier ∧ Axis G H n' f ∧ ∀ x, read G f x = q.val x := by
  obtain ⟨f,m,e⟩ := V.func H.carrier G.carrier (fun x => (q.val (Point.read H x)).v)
    (q.df (DG.read (DF.input V))).val (fun _ _ => Point.mem _)
  have h (x : Point H) : read G f x = q.val x := by
    rw [read,e _ x.mem,Point.read_v,Point.read_v]
  refine ⟨f,m,?_,h⟩
  simp only [Axis,h]
  exact ⟨q.times,t,k⟩

variable (E' : Box D) (w : Bilinear G G D) (W : Bilinear V₁ V₂ E'.H)

def Valid (i p : V.obj) :=
  Axis G V₁ (N.read V i).next (π₀ V p) ∧ Axis G V₂ (N.read V i).next (π₁ V p) ∧
    ∀ x y, w.val (read G (π₀ V p) x) (read G (π₁ V p) y) = E'.get (W.val x y) i

theorem validD : Internal2 V (Valid E' w W) := by
  intro _ _ _ _ i p
  apply DP.both (axisD _ _ (DN.read i).next (fieldDF _ false p))
  apply DP.both (axisD _ _ (DN.read i).next (fieldDF _ true p))
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  exact IU16410.DP.eqG (w.df (readD (fieldDF _ false p.up.up) (DG.read DF.here1))
      (readD (fieldDF _ true p.up.up) (DG.read (DF.here _))))
    (E'.df (W.df (DG.read DF.here1) (DG.read (DF.here _))) i.up.up)

end Residue
end Interval
end IU1636.Relative
