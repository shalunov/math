import GuestExtend1636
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
namespace Guest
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
open Resolution (Choice)
variable {R : Resolution.Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}
open Normalized (Extension along along_at)
variable {E' : Extension R Y' w p'}
variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I} {U : Sparse.Sum R.L.H I}
variable {f : Arrow G H} {q : Cosets.Quot (f.image (whole G)) T'}

def self (E : Extension R Y' w p') : OneCircle.Host p' :=
  ⟨E.H,E.H,E.Q,E.Q,E.swap,E.swap,E.law,E.law,E.val,E.borel⟩

theorem both (E : Extension R Y' w p') (g : Abelian G) (P : Presentation V G.carrier)
    (h : TorsionPairs.Universal w) : OneCircle.Both (self E) := by
  intro J K j k l m v
  obtain ⟨A,⟨r⟩⟩ := Cosets.restrict (tor j)
  obtain ⟨B,⟨s⟩⟩ := Cosets.restrict (tor k)
  obtain ⟨a,u⟩ := torsion r j
  obtain ⟨b,t⟩ := torsion s k
  obtain ⟨p,q,_,_,e⟩ := h A B a b u t (IU16410.ZFCModel.trans (sub_bound r.sub) l)
    (IU16410.ZFCModel.trans (sub_bound s.sub) m) (Truncation.pull v r.toArrow s.toArrow)
  obtain ⟨p',i⟩ := extend E g (Essential.small P) j l r p
  obtain ⟨q',o⟩ := extend E g (Essential.small P) k m s q
  refine ⟨p',q',?_⟩
  intro x y α β
  change E.val.val (p'.val x) (q'.val y) = v.val x y
  have f : ∀ x y, E.val.val (p'.val (r.val x)) (q'.val (s.val y)) = v.val (r.val x) (s.val y) := by
    intro x y
    rw [i,o,E.exact_val]
    exact e x y
  have z := f (Point.read A x.v) (Point.read B y.v)
  rwa [r.back α,s.back β] at z

theorem universal (u : Displays V) (d : Abelian D) (v : BorelFunctions.Roots p')
    (l : Law p') : ∃ M : OneCircle.Host p', OneCircle.Universal M := by
  obtain ⟨R⟩ := Resolution.cover V
  obtain ⟨G,P,w,g,h,b,t,e⟩ := TorsionPairs.host u d v.div l
  obtain ⟨Y⟩ := Rational.dual R.K g
  obtain ⟨E⟩ := Normalized.enlargement R Y g h b t d l v
  exact OneCircle.finish u d v.div l (self E) (both E g P e)

def Represents (t : Bilinear G G D) :=
  ∀ H K : GroupCode V, Abelian H → Abelian K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
      ∀ b : Bilinear H K D, Palette.Factors b t

theorem diagonal (M : OneCircle.Host p') (h : OneCircle.Universal M) :
    ∃ (H : GroupCode V) (P : Presentation V H.carrier) (t : Bilinear H H D),
      Abelian H ∧ Law P ∧ t.Borel P P p' ∧ Represents t := by
  obtain ⟨T⟩ := twist (null M.X M.Y) M.right
  obtain ⟨P,i⟩ := Normalized.product T M.law₁ M.law₂
  refine ⟨_,P,entry T M.t,swap T M.left M.right,i.law,
    fun a s t => M.borel a (i.fst a s) (i.snd a t),?_⟩
  intro A B a b l m w
  obtain ⟨p,q,r,s,e⟩ := h A B a b l m w
  refine ⟨Summands.compose p (Normalized.first T),Summands.compose q (Normalized.last T),
    fun _ _ t => r (T.same.mp t).1,fun _ _ t => s (T.same.mp t).2,?_⟩
  exact fun x y => (entry_eq T M.t _ _ _ _).trans (e x y)
end Guest
end Interval
end IU1636.Relative
