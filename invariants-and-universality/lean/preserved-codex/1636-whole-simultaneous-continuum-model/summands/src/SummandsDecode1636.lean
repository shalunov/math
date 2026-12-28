import SummandsRelation1636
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
namespace Summands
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
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}

theorem decode (r : Realization P₃)
    (v : Linear V.toSets G.carrier G.mul H.carrier H.mul r.R r.M f) :
    ∃ w : Bilinear G H D', ∀ x y, P₃.put (w.val x y).v = V.productAt f x.v y.v := by
  obtain ⟨⟨B,b,m⟩,l,h⟩ := v
  let t (x : Point G) (y : Point H) :=
    Point.read D' (P₃.read (V.ev f (V.ordered x.v y.v)))
  have e (x y) : P₃.put (t x y).v = V.productAt f x.v y.v := by
    unfold t
    rw [ev_map m (pair_of b x.mem y.mem)]
    obtain ⟨z,u⟩ := r.along (m.2 _ (pair_of b x.mem y.mem)).1
    unfold Sets.productAt
    rw [←u,P₃.left _ z.mem,Point.read_v]
  refine ⟨⟨t,fun x y => DG.read (P₃.decode ((DF.const _ _).ev (x.val.ordered y.val))),?_,?_⟩,e⟩
  · intro x y z
    apply Point.ext
    apply P₃.injective (Point.mem _) (Point.mem _)
    rw [e,←r.times,e,e]
    exact l _ _ _ x.mem y.mem z.mem
  intro x y z
  apply Point.ext
  apply P₃.injective (Point.mem _) (Point.mem _)
  rw [e,←r.times,e,e]
  exact h _ _ _ x.mem y.mem z.mem

theorem into (r : Realization P₂) (q : Arrow G H) (j : Function.Injective q.val) :
    ∃ f, Into V.toSets G.carrier G.mul r.R r.M f ∧
      ∀ x : Point G, V.app f x.v = P₂.put (q.val x).v := by
  obtain ⟨f,m,e⟩ := V.func G.carrier r.R (fun x => P₂.put (q.val (Point.read G x)).v)
    (P₂.encode (q.df (DG.read (DF.input _))).val)
    (fun _ _ => (r.domain _).mpr ⟨_,Point.mem _,rfl⟩)
  have v (x : Point G) : V.app f x.v = P₂.put (q.val x).v := by
    rw [←ev_map m x.mem,e _ x.mem,Point.read_v]
  refine ⟨_,⟨m,?_,?_⟩,v⟩
  · intro x y a b h
    let u : Point G := ⟨x,a⟩
    let w : Point G := ⟨y,b⟩
    exact congrArg Point.v (j (Point.ext (P₂.injective (q.val u).mem (q.val w).mem
      ((v u).symm.trans (h.trans (v w))))))
  intro x y a b
  let u : Point G := ⟨x,a⟩
  let w : Point G := ⟨y,b⟩
  change V.app f (u*w).v = V.productAt _ (V.app f u.v) (V.app f w.v)
  rw [v,v,v,r.times,q.times]

end Summands
end Interval
end IU1636.Relative
