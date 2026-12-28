import OneCircleReading1636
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

def Reads (t : Bilinear T' W' D) :=
  ∀ G H : GroupCode V, Abelian G → Abelian H → All G → Clear H →
    V.AtMost G.carrier (V.power V.omega) → V.AtMost H.carrier (V.power V.omega) →
    ∀ w : Bilinear G H D, ∃ (p : Arrow G T') (q : Arrow H W'), Function.Injective p.val ∧
      ∀ x y, t.val (p.val x) (q.val y) = w.val x y

theorem complete (C : Circle V) (E : Entries C.G D) (B : Sparse.Sum C.G (Tag V))
    {F : Sparse.Sum D (Tag V)} (O : Fold.Operator F) (Y : Dual C.G B.H)
    (r : E.Universal) (d : Abelian D) (v : Divisible D) : Reads (tensor E B O Y) := by
  intro G H a b t c l m w
  obtain ⟨N⟩ := direct_sum C.swap (V.power V.omega)
  obtain ⟨p,f,φ,u,i,g,h,e,k⟩ := Essential.records C N a t l b c m d v w
  obtain ⟨j,z,_,s,y,em,eq⟩ := read_rows E B O r (V.refl_bound _) g h
  obtain ⟨q,o⟩ := Rational.collect_rows Y (Rational.flip (Residue.post f s))
  have a (x : Point N.H) (y : Point H) :
      (tensor E B O Y).val (s.val x) (q.val y) = u.val x y := by
    refine Fold.unique (B':=N) (q:=Summands.compose s (Residue.left (tensor E B O Y) (q.val y)))
      (r:=Residue.left u y) ?_ x
    intro i b t
    change (tensor E B O Y).val (s.val _) _ = u.val _ _
    rw [em _ b,entry _ _ _ _ (ev_mem z b),o]
    exact (eq i b _).trans (e i b t y)
  exact ⟨Summands.compose p s,q,y.comp i,fun x y => (a _ _).trans (k x y)⟩

theorem dual_clear (L : Dual G H) (v : Divisible G) : Clear L.H := by
  rintro x ⟨n,b,h⟩
  apply L.ext
  intro z
  obtain ⟨u,rfl⟩ := v _ b z
  have e := (Residue.right L.eval x).pow u n
  have j := (Residue.left L.eval u).pow x n
  exact e.trans (j.symm.trans ((congrArg (Residue.left L.eval u).val h).trans
    ((Residue.left L.eval u).one.trans (Residue.left L.eval _).one.symm)))

theorem host (u : Displays V) (d : Abelian D) (v : Divisible D) (l : Law p') :
    ∃ (G H : GroupCode V) (P : Presentation V G.carrier) (Q : Presentation V H.carrier)
      (t : Bilinear G H D),
      Abelian G ∧ All G ∧ Divisible G ∧ Abelian H ∧ Clear H ∧ Law P ∧ Law Q ∧
      t.Borel P Q p' ∧ Reads t := by
  obtain ⟨C⟩ := circle V
  obtain ⟨R⟩ := Palette.present C.count C.G.unit_mem
  obtain ⟨E,b,r⟩ := Entries.universal u C.count R d l
  obtain ⟨B,P,_,w,m,_⟩ := standard_sum (Charts.tags V) C.swap (Palette.law C.count R)
  obtain ⟨Y⟩ := Rational.dual C.G B.abelian
  obtain ⟨Q,k,e⟩ := present Y C.count R m
  obtain ⟨F⟩ := direct_sum d (Tag V)
  obtain ⟨O⟩ := operator F d
  obtain ⟨_,s⟩ := layout (Charts.tags V) p' D.unit_mem F.carrier
  exact ⟨_,_,P,Q,_,B.abelian,Essential.all_sum (C:=C) B,div_sum B C.divisible,Y.swap,
    dual_clear Y C.divisible,m,k,borel E B O Y w s l b e,complete C E B O Y r d v⟩
end OneCircle
end Interval
end IU1636.Relative
