import ResidueCodes1636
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

variable (E' : Box D) (W : Bilinear V₁ V₂ E'.H)
def slot (i : V.obj) (u : V.mem i V.omega) : Bilinear V₁ V₂ D where
  val x y := E'.get (W.val x y) i
  df x y := E'.df (W.df x y) (DF.const _ _)
  left _ _ _ := by rw [W.left,E'.times _ _ u]
  right _ _ _ := by rw [W.right,E'.times _ _ u]

theorem codes (r : Represents w) (a : Abelian V₁) (b : Abelian V₂)
    (l : V.AtMost V₁.carrier (V.power V.omega)) (m : V.AtMost V₂.carrier (V.power V.omega)) :
    ∃ f, ∀ i, V.mem i V.omega → Valid E' w W i (V.ev f i) := by
  obtain ⟨X,s⟩ := V.map_space V₁.carrier G.carrier
  obtain ⟨Y,t⟩ := V.map_space V₂.carrier G.carrier
  obtain ⟨R,h⟩ := V.defineRel V.omega (cross V X Y) (Valid E' w W)
    (validD _ _ _ DF.here1 (DF.here _))
  obtain ⟨f,j,k⟩ := select h (fun i u => by
    let n : V.N := ⟨i,u⟩
    obtain ⟨p,q,c,d,e,y,o⟩ := r _ _ a b l m n.next (N.pos (N.next_ne _)) (slot E' W i u)
      (fun x z => E'.kills (W.val x z) n)
    obtain ⟨g,wg,vg,ag⟩ := code p c e
    obtain ⟨v,wv,vv,av⟩ := code q d y
    refine ⟨_,pair_mem ((s _).mpr wg) ((t _).mpr wv),?_⟩
    change Valid E' w W n.val (V.ordered g v)
    simp only [Valid,N.read_val,π₀_pair,π₁_pair,ag,av]
    exact ⟨vg,vv,o⟩)
  exact ⟨_,fun _ u => by rw [ev_map j u];exact k _ u⟩

def Residual (G : GroupCode V) (x : Point G) :=
  ∀ n : V.N, 0 < n → multiples G n x

def Separated (G : GroupCode V) := ∀ x : Point G, Residual G x → x = 1

theorem assemble (B : Box G) (d : InternalFn V α)
    (e : ∀ i, V.mem i V.omega → Axis G H (N.read V i).next (α i)) :
    ∃ p : Arrow H B.H, (∀ x, p.val x = 1 ↔ Residual H x) ∧
      ∀ x i, V.mem i V.omega → B.get (p.val x) i = read G (α i) x := by
  let v (x : Point H) (i) := read G (α i) x
  have h (x) : InternalFn V (fun i => (v x i).v) :=
    fun t => (readD (d t) (DG.const _ _)).val
  have c (x) (n : V.N) : power (v x n.val) n.next = 1 := by
    have l := (e _ n.nat).2.1 x
    rw [N.read_val] at l
    exact l
  let u (x) := B.pack (v x)
  have g (x i) (l : V.mem i V.omega) : B.get (u x) i = read G (α i) x :=
    B.unpack (h x) (c x) l
  refine ⟨⟨u,fun t => B.packD (fun _ => h _) (readD (d (DF.here _)) t.up.up),?_⟩,?_,g⟩
  · intro x y
    apply B.ext
    intro i
    rw [B.times _ _ i.nat,g _ _ i.nat,g _ _ i.nat,g _ _ i.nat,(e _ i.nat).1]
  intro x
  change u x = 1 ↔ _
  constructor
  · intro k n a
    obtain ⟨i,rfl⟩ := n.pred.resolve_left a.ne'
    have b := (e _ i.nat).2.2 x
    rw [N.read_val,←g _ _ i.nat,k,B.one i.nat] at b
    exact b.mp rfl
  intro k
  apply B.ext
  intro i
  rw [g _ _ i.nat,B.one i.nat,(e _ i.nat).2.2,N.read_val]
  exact k _ (N.pos (N.next_ne _))

end Residue
end Interval
end IU1636.Relative
