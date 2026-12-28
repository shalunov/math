import GuestAmalgam1636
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

theorem quotient (g : Abelian G) (v : Divisible G) (q : Cosets.Quot K' H) :
    Abelian H ∧ Divisible H := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := q.onto x
    obtain ⟨y,rfl⟩ := q.onto y
    rw [←q.times,←q.times,g]
  intro n a y
  obtain ⟨x,rfl⟩ := q.onto y
  obtain ⟨z,e⟩ := v n a x
  exact ⟨_,(q.toArrow.pow z n).symm.trans (congrArg q.val e)⟩

theorem extend (E : Extension R Y' w p') (g : Abelian G)
    (s : V.AtMost G.carrier (V.power V.omega)) (a : Abelian H)
    (b : V.AtMost H.carrier (V.power V.omega))
    (r : Restriction (Tor (G:=H)) W') (p : Arrow W' G) :
    ∃ t : Arrow H E.H, ∀ x, t.val (r.val x) = E.embed.val (p.val x) := by
  obtain ⟨L,d,v,_,m⟩ := universal_divisible V
  obtain ⟨_,e,j⟩ := m G g s
  let f := Arrow.ofMap e
  have i : Function.Injective f.val := fun x y k => Point.ext (j _ _ x.mem y.mem (congrArg Point.v k))
  obtain ⟨T,_,⟨q⟩⟩ := (Essential.normal d (f.subgroup (all_group G))).quotient
  obtain ⟨u,k⟩ := quotient d v q
  obtain ⟨l,h⟩ := through a d v r.toArrow (Summands.compose p f) (by
    intro x w
    rw [r.inj (w.trans r.toArrow.one.symm),Arrow.one])
  have z (x) : l.val (r.val x) = f.val (p.val x) := h x
  obtain ⟨I,_,_,_,c⟩ := Rational.represent R.L a b
  obtain ⟨U⟩ := direct_sum R.L.swap I
  obtain ⟨B⟩ := direct_sum R.swap I
  obtain ⟨y,_,n⟩ := c U
  obtain ⟨t,o⟩ := through U.abelian u k y (Summands.compose l q.toArrow) (by
    intro x w
    have α := r.back ((n _).mp w)
    exact (q.kernel _).mpr ⟨_,True.intro,(z _).symm.trans (congrArg l.val α)⟩)
  obtain ⟨t',o'⟩ := combine E B U d q i y l t o
  exact ⟨t',fun x => o' _ _ ((n _).mpr (r.mem x)) (z x)⟩

theorem torsion (r : Restriction (Tor (G:=G)) H) (g : Abelian G) :
    Abelian H ∧ All H := by
  constructor
  · intro x y
    apply r.inj
    rw [r.times,r.times,g]
  intro x
  obtain ⟨n,b,t⟩ := r.mem x
  exact ⟨_,b,r.inj (by rw [r.toArrow.pow,t,r.toArrow.one])⟩
end Guest
end Interval
end IU1636.Relative
