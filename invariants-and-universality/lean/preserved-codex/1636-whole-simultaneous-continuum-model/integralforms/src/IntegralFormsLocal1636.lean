import IntegralFormsBasis1636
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

def eval (D : GroupCode V) (f : V.obj) (x y : Point G) :=
  Point.read D (V.ev f (V.ordered x.v y.v))

theorem evalD {x y : 𝒳 → Point G} {f : 𝒳 → V.obj} (p : DF 𝒞 f) (u : DG 𝒞 x) (v : DG 𝒞 y) :
    DG 𝒞 (fun t => eval D (f t) (x t) (y t)) :=
  DG.read (p.ev (u.val.ordered v.val))

def Local (b : Bilinear G G D) (X f : V.obj) :=
  (∀ x y : Point G, part G X x → part G X y →
    eval D f x y * (eval D f y x)⁻¹ = b.val x y) ∧
  ∀ x y z : Point G, part G X x → part G X y → part G X z →
    eval D f (x*y) z = eval D f x z * eval D f y z ∧
    eval D f x (y*z) = eval D f x y * eval D f x z

theorem localD (b : Bilinear G G D) {x f : 𝒳 → V.obj} (d : DF 𝒞 x) (p : DF 𝒞 f) :
    DP 𝒞 (fun t => Local b (x t) (f t)) := by
  unfold Local part
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply DP.imp (DP.mem (DG.read (G:=G) DF.here1).val d.up.up)
    apply DP.imp (DP.mem (DG.read (G:=G) (DF.here _)).val d.up.up)
    exact IU16410.DP.eqG ((evalD p.up.up (DG.read DF.here1) (DG.read (DF.here _))).mul
      (evalD p.up.up (DG.read (DF.here _)) (DG.read DF.here1)).inv)
      (b.df (DG.read DF.here1) (DG.read (DF.here _)))
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (DP.mem (DG.read (G:=G) DF.here2).val d.up.up.up)
  apply DP.imp (DP.mem (DG.read (G:=G) DF.here1).val d.up.up.up)
  apply DP.imp (DP.mem (DG.read (G:=G) (DF.here _)).val d.up.up.up)
  all_goals
    apply DP.both <;> apply IU16410.DP.eqG <;>
      repeat' first | apply evalD p.up.up.up | apply DG.mul | apply DG.read
                    | apply DF.here2 | apply DF.here1 | apply DF.here

theorem local_form (d : Abelian D) (g : Abelian G)
    (h : Cyclic.Group (part G X)) (s : Basis (part G X) I)
    (z : V.AtMost G.carrier V.omegaTwo) (b : Bilinear G G D) (e : ∀ x, b.val x x = 1) :
    ∃ f, V.Map f (cross V G.carrier G.carrier) D.carrier ∧ Local b X f := by
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict h
  obtain ⟨w,t⟩ := skew_on r s g d z b e
  let v (x : Point G) := Point.read H x.v
  obtain ⟨f,m,u⟩ := V.func (cross V G.carrier G.carrier) D.carrier
    (fun i => (w.val (Heisenberg.left H i) (Heisenberg.right H i)).v)
    (w.df (leftD (DF.input V)) (rightD (DF.input V))).val (fun _ _ => Point.mem _)
  have l (x y : Point G) : eval D f x y = w.val (v x) (v y) := by
    rw [eval,u _ (pair_mem x.mem y.mem),Point.read_v,Heisenberg.left,Heisenberg.right,π₀_pair,π₁_pair]
  have k (x y) (a : part G X x) (c : part G X y) : v (x*y) = v x * v y := by
    apply r.inj
    unfold v
    rw [r.times,r.back a,r.back c,r.back (h.times a c)]
  refine ⟨_,m,?_,?_⟩
  · intro x y a c
    rw [l,l,t]
    unfold v
    rw [r.back a,r.back c]
  intro x y z a c i
  simp only [l,k _ _ a c,k _ _ c i,w.left,w.right,and_self]

end IntegralForms
end Interval
end IU1636.Relative
