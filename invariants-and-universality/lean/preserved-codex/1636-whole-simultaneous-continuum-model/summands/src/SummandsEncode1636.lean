import SummandsDecode1636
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

theorem encode (s : Realization P₁) (r : Realization P₃)
    (w : Bilinear G G D') (b : w.Borel P₁ P₁ P₃) :
    ∃ f, Table V.toSets s.R r.R P₁.K P₃.K f ∧ Linear V.toSets s.R s.M s.R s.M r.R r.M f ∧
      ∀ x y : Point G, V.productAt f (P₁.put x.v) (P₁.put y.v) = P₃.put (w.val x y).v := by
  obtain ⟨F,h,t⟩ := s.domain.transport
    (δ:=fun x y => (w.val (Point.read G x) (Point.read G y)).v) r.domain
    (fun x y => (w.df (DG.read x) (DG.read y)).val) (fun _ _ _ _ => Point.mem _)
    (fun a x y => b a (Law.read x) (Law.read y))
  have e (x y : Point G) : V.productAt F (P₁.put x.v) (P₁.put y.v) = P₃.put (w.val x y).v := by
    rw [t _ _ x.mem y.mem,Point.read_v,Point.read_v]
  refine ⟨_,h,⟨h.1,?_,?_⟩,e⟩
  all_goals
    intro x y z a c l
    obtain ⟨x,rfl⟩ := s.along a
    obtain ⟨y,rfl⟩ := s.along c
    obtain ⟨z,rfl⟩ := s.along l
    simp only [s.times,e,r.times,w.left,w.right]

def All (V : Sets.{0}) (X M D T w : V.obj) :=
  ∀ Y N i I Z L j J f, Discrete.AbelianOn V Y N i I → Discrete.AbelianOn V Z L j J →
    Killed V Y N i → Killed V Z L j → V.AtMost Y (V.power V.omega) →
    V.AtMost Z (V.power V.omega) → Linear V Y N Z L D T f →
    ∃ q r, Into V Y N X M q ∧ Into V Z L X M r ∧
      ∀ x y, V.mem x Y → V.mem y Z → V.productAt w (V.app q x) (V.app r y) = V.productAt f x y

theorem transport (s : Realization P₁) (r : Realization P₃)
    (w : Bilinear G G D') (b : w.Borel P₁ P₁ P₃) (a : Universal w) :
    ∃ f, Table V.toSets s.R r.R P₁.K P₃.K f ∧ Linear V.toSets s.R s.M s.R s.M r.R r.M f ∧
      All V.toSets s.R s.M r.R r.M f := by
  obtain ⟨u,p,t,e⟩ := encode s r w b
  refine ⟨u,p,t,?_⟩
  intro Y N i I Z L j J f y z c d h k l
  let U := Conjugation.group y.1
  let W := Conjugation.group z.1
  obtain ⟨v,m⟩ := decode (G:=U) (H:=W) r l
  obtain ⟨q,g,x,o,n⟩ := a U W (Discrete.abelian y) (Discrete.abelian z)
    ((killed U).mp c) ((killed W).mp d) h k v
  obtain ⟨q',q₁,q₂⟩ := into s q x
  obtain ⟨g',g₁,g₂⟩ := into s g o
  refine ⟨_,_,q₁,g₁,?_⟩
  intro i j hi hj
  let x : Point U := ⟨_,hi⟩
  let y : Point W := ⟨_,hj⟩
  change V.productAt u (V.app q' x.v) (V.app g' y.v) = V.productAt f x.v y.v
  rw [q₂,g₂,e,n,m]

end Summands
end Interval
end IU1636.Relative
