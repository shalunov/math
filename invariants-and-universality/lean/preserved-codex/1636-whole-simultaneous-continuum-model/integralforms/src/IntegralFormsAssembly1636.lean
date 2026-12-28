import IntegralFormsAverage1636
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
namespace IntegralForms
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
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
open Stitch (Late)
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}

theorem family (a : Abelian G) (d : Abelian D) (s : Cyclic.Sequence G U J)
    (z : V.AtMost G.carrier V.omegaTwo) (b : Bilinear G G D) (e : ∀ x, b.val x x = 1) :
    ∃ f, ∀ n : V.N, Local b (V.ev U n.val) (V.ev f n.val) := by
  obtain ⟨M,h⟩ := V.map_space (cross V G.carrier G.carrier) D.carrier
  obtain ⟨r,l⟩ := V.defineRel V.omega M (fun i g => Local b (V.ev U i) g)
    (localD b ((DF.const _ _).ev DF.here1) (DF.here _))
  obtain ⟨f,m,t⟩ := select l (fun i u => by
    obtain ⟨k,c⟩ := s.2.2.1 ⟨_,u⟩
    obtain ⟨g,v,y⟩ := local_form d a k c z b e
    exact ⟨g,(h _).mpr v,y⟩)
  exact ⟨_,fun n => by rw [ev_map m n.nat];exact t _ n.nat⟩

variable (C' : Cube D V.omega) (f : V.obj)
def values (D : GroupCode V) (f : V.obj) (x y : Point G) (i : V.obj) :=
  (eval D (V.ev f i) x y).v

theorem valuesD (D : GroupCode V) (x y : Point G) : InternalFn V (values D f x y) :=
  fun i => (evalD ((DF.const _ f).ev i) (DG.const _ x) (DG.const _ y)).val

def seq (x y : Point G) : Point C'.H :=
  ⟨vec V V.omega (values D f x y), (C'.carrier _).mpr
    (vector (valuesD f D x y) (fun _ _ => Point.mem _))⟩

theorem seqD {x y : 𝒳 → Point G} (u : DG 𝒞 x) (v : DG 𝒞 y) :
    DG 𝒞 (fun t => seq C' f (x t) (y t)) :=
  vectorsDF (φ:=fun t => values D f (x t) (y t)) (fun _ => valuesD _ _ _ _)
    (evalD ((DF.const _ f).ev (DF.here _)) u.up.up v.up.up).val

theorem at_seq (x y : Point G) (n : V.N) :
    C'.get (seq C' f x y) n.val = eval D (V.ev f n.val) x y := by
  apply Point.ext
  rw [Cube.get,point_v (C'.map _) n.nat,ev_map (C'.map _) n.nat]
  exact value (valuesD f D x y) n.nat

end IntegralForms
end Interval
end IU1636.Relative
