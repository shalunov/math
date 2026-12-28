import OneCircleMerge1636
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
namespace OneCircle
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
variable {L : Dual G H}
variable {B : Sparse.Sum G I} {F₁ : Sparse.Sum D I} {E : Entries G D}
  {Y₁ : Dual G B.H} {O₁ : Fold.Operator F₁}
variable {P₀ : Presentation V I} {Q₀ : Presentation V B.H.carrier}
  {R₀ : Presentation V F₁.H.carrier} {U₀ : Presentation V Y₁.H.carrier}

def Off (L : Host p') :=
  ∀ G H : GroupCode V, Abelian G → Abelian H →
    V.AtMost G.carrier (V.power V.omega) → V.AtMost H.carrier (V.power V.omega) →
    ∀ w : Bilinear G H D, Quiet w → Palette.Factors w L.t

theorem mixed (u : Displays V) (d : Abelian D) (v : Divisible D) (l : Law p') :
    ∃ L : Host p', Off L := by
  obtain ⟨S,T,P,Q,t,a,_,k,b,_,i,j,m,h⟩ := host u d v l
  let L : Host p' := ⟨S,T,P,Q,a,b,i,j,t,m⟩
  obtain ⟨X,R,_,g,_,_,r,_,_,f⟩ := Rational.closed u
  obtain ⟨z,zb,y⟩ := f D p' d v l
  let K : Host p' := ⟨X,X,R,R,g,g,r,r,z,zb⟩
  obtain ⟨N,e⟩ := L.flip.merge K d l
  obtain ⟨M,o⟩ := L.merge N d l
  obtain ⟨W,w⟩ := M.pad
  refine ⟨W,?_⟩
  intro G H s p x q c u
  apply w G H s p x q c
  obtain ⟨α,β,first,_⟩ := correct a k h s p x q c u
  let t₁ := Truncation.pull t α β
  let c₁ := diff d c t₁
  apply o G H c t₁ ⟨α,β,fun _ _ => rfl⟩
  have cleared (x y) (b : Tor x) : c₁.val x y = 1 :=
    mul_inv_eq_one.mpr (first x y b).symm
  obtain ⟨γ,δ,last,kills⟩ := correct a k h p s q x (Rational.flip c₁)
    (fun _ _ _ t => cleared _ _ t)
  let t₂ := Rational.flip (Truncation.pull t γ δ)
  apply e G H c₁ t₂ ⟨δ,γ,fun _ _ => rfl⟩
  have zero : Rational.Vanishes (diff d c₁ t₂) := by
    rintro x y (b|b)
    · change c₁.val x y * (t.val (γ.val y) (δ.val x))⁻¹ = _
      rw [cleared _ _ b,kills _ b,show t.val (γ.val y) 1 = 1 from (Residue.right t _).one,
        inv_one,one_mul]
    exact mul_inv_eq_one.mpr (last y x b).symm
  obtain ⟨p,q,_,_,j⟩ := Rational.final_part y s p x q _ zero
  exact ⟨p,q,j⟩

def Both (L : Host p') :=
  ∀ G H : GroupCode V, Abelian G → Abelian H →
    V.AtMost G.carrier (V.power V.omega) → V.AtMost H.carrier (V.power V.omega) →
    ∀ w : Bilinear G H D, ∃ (p : Arrow G L.X) (q : Arrow H L.Y), ∀ x y,
      Tor x → Tor y → L.t.val (p.val x) (q.val y) = w.val x y

def Universal (L : Host p') :=
  ∀ G H : GroupCode V, Abelian G → Abelian H →
    V.AtMost G.carrier (V.power V.omega) → V.AtMost H.carrier (V.power V.omega) →
    ∀ w : Bilinear G H D, Palette.Factors w L.t

theorem finish (u : Displays V) (d : Abelian D) (v : Divisible D) (l : Law p')
    (L : Host p') (h : Both L) : ∃ M : Host p', Universal M := by
  obtain ⟨K,k⟩ := mixed u d v l
  obtain ⟨N,r⟩ := L.merge K d l
  obtain ⟨M,e⟩ := N.pad
  refine ⟨M,?_⟩
  intro G H a b m n w
  obtain ⟨p,q,f⟩ := h G H a b m n w
  let t := Truncation.pull L.t p q
  have z : Quiet (diff d w t) := fun x y i j => mul_inv_eq_one.mpr (f x y i j).symm
  obtain ⟨s,y,_,_,o⟩ := k G H a b m n _ z
  exact e G H a b m n w (r G H w t ⟨p,q,fun _ _ => rfl⟩ ⟨s,y,o⟩)
end OneCircle
end Interval
end IU1636.Relative
