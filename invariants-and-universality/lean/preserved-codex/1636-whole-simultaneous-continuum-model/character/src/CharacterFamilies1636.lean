import CharacterRoots1636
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
namespace Character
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
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
variable {M : Dual T' D} {N : Dual H D} {B : Sparse.Sum C.G (Tag V)} {Y' : Dual C.G B.H}
variable {PB : Presentation V B.H.carrier} {PY : Presentation V Y'.H.carrier}

def Closed (P : Presentation V G.carrier) :=
  ∃ t : Bilinear G G G, t.Borel P P P ∧ Complete t

theorem rational (c : Clear G) {t : Bilinear G G G} (b : t.Borel P₁ P₁ P₁)
    (r : Rational.Universal t) : Closed P₁ := by
  refine ⟨t,b,?_⟩
  intro H K h k l m v
  obtain ⟨p,q,_,_,e⟩ := Rational.final_part r h k l m v (Rational.clear_output c v)
  exact ⟨p,q,e⟩

theorem residue {t : Bilinear G G G} (b : t.Borel P₁ P₁ P₁)
    (r : Residue.Complete t) : Closed P₁ := by
  refine ⟨t,b,?_⟩
  intro H K h k l m v
  obtain ⟨p,q,_,_,e⟩ := r H K h k l m v
  exact ⟨p,q,e⟩

theorem product {T : Twist (null G H)} {P : Presentation V T.H.carrier}
    (j : Normalized.Product V G H P₁ P₂ T P) (b : Closed P₁) (c : Closed P₂) :
    Closed P := by
  obtain ⟨w,e,a⟩ := b
  obtain ⟨v,f,k⟩ := c
  let i := Heisenberg.pull (row T) w
  let r := Heisenberg.pull (col T) v
  let t : Bilinear T.H T.H T.H :=
    { val x y := T.pair (i.val x y) (r.val x y)
      df x y := T.pairD (i.df x y) (r.df x y)
      left := by
        intro x y z
        rw [i.left,r.left,T.product]
        exact congrArg (T.pair _) (mul_one _).symm
      right := by
        intro x y z
        rw [i.right,r.right,T.product]
        exact congrArg (T.pair _) (mul_one _).symm }
  refine ⟨t,fun u x y => j.merge u (e u (j.fst u x) (j.fst u y))
    (f u (j.snd u x) (j.snd u y)),?_⟩
  intro A B h g l m s
  obtain ⟨p,q,d⟩ := a A B h g l m (Residue.post s (row T))
  obtain ⟨x,y,o⟩ := k A B h g l m (Residue.post s (col T))
  refine ⟨both T p x,both T q y,?_⟩
  intro α β
  apply projections T
  · simp only [t,i,Heisenberg.pull,both,Heisenberg.row_eq]
    exact d _ _
  simp only [t,r,Heisenberg.pull,both,col_eq]
  exact o _ _

structure Factors (V : ZFCModel.{0}) where
  S : GroupCode V
  Y : GroupCode V
  X : GroupCode V
  P : Presentation V S.carrier
  Q : Presentation V Y.carrier
  R : Presentation V X.carrier
  s : Abelian S
  y : Abelian Y
  x : Abelian X
  root : BorelFunctions.Roots P
  l : Law P
  m : Law Q
  n : Law R
  cy : Closed Q
  cx : Closed R
  read : ∀ (D : GroupCode V) (A : Presentation V D.carrier),
    Abelian D → Divisible D → Law A →
      ∃ w : Bilinear S Y D, w.Borel P Q A ∧ OneCircle.Reads w
  ratio : ∀ (D : GroupCode V) (A : Presentation V D.carrier),
    Abelian D → Divisible D → Law A →
      ∃ w : Bilinear X X D, w.Borel R R A ∧ Rational.Universal w

theorem factors (u : Displays V) : Nonempty (Factors V) := by
  obtain ⟨S,Y,P,Q,t,s,_,v,l,y,_,m,b,e,h⟩ := closed u
  obtain ⟨X,R,w,x,c,_,n,f,k,d⟩ := Rational.closed u
  exact ⟨⟨S,Y,X,P,Q,R,s,y,x,v,l,m,n,⟨t,b,e⟩,rational c f k,h,d⟩⟩
end Character
end Interval
end IU1636.Relative
