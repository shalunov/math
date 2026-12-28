import CharacterChart1636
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

def Complete (w : Bilinear G G D) :=
  ∀ H K : GroupCode V, Abelian H → Abelian K →
    V.AtMost H.carrier (V.power V.omega) → V.AtMost K.carrier (V.power V.omega) →
    ∀ v : Bilinear H K D, ∃ (p : Arrow H G) (q : Arrow K G),
      ∀ x y, w.val (p.val x) (q.val y) = v.val x y

theorem on_clear (C : Circle V) (B : Sparse.Sum C.G (Tag V)) (Y : Dual C.G B.H)
    {w : Bilinear B.H Y.H B.H} (h : OneCircle.Reads w)
    {t : Bilinear Y.H Y.H Y.H} (j : ∀ x y z, Y.eval.val (t.val x y) z = w.val (Y.eval.val x z) y)
    (g : Abelian G) (k : Abelian H) (c : Clear G) (d : Clear H)
    (l : V.AtMost G.carrier (V.power V.omega)) (m : V.AtMost H.carrier (V.power V.omega))
    (v : Bilinear G H Y.H) :
    ∃ (p : Arrow G Y.H) (q : Arrow H Y.H), ∀ x y, t.val (p.val x) (q.val y) = v.val x y := by
  obtain ⟨L⟩ := Rational.dual H B.abelian
  obtain ⟨b,e⟩ := curry L (exchange Y v)
  obtain ⟨S⟩ := direct_sum C.swap (V.power V.omega)
  obtain ⟨u,r⟩ := Essential.cover C S g c l
  obtain ⟨f,i⟩ := r L.H L.swap (L.divisible k d B.abelian (div_sum B C.divisible)) b
  let z := Truncation.pull L.eval f (idArrow H)
  have a : V.AtMost S.H.carrier (V.power V.omega) := by
    obtain ⟨P⟩ := Palette.present C.count C.G.unit_mem
    obtain ⟨Q,_⟩ := layout (Charts.cube V V.omega (V.refl_bound _)) P C.G.unit_mem S.carrier
    exact Essential.small Q
  obtain ⟨p,q,_,o⟩ := h S.H H S.abelian k (Essential.all_sum (C:=C) S) d a m z
  obtain ⟨s,b'⟩ := Rational.collect_rows Y (Rational.flip (Residue.post u p))
  refine ⟨s,q,?_⟩
  intro x y
  apply Y.ext
  intro k
  have a : Y.eval.val (s.val x) k = p.val (u.val k x) := b' x k
  rw [j,a,o]
  change L.eval.val (f.val (u.val k x)) y = _
  rw [i,e]
  rfl

theorem complete (C : Circle V) (B : Sparse.Sum C.G (Tag V)) (Y : Dual C.G B.H)
    {w : Bilinear B.H Y.H B.H} (h : OneCircle.Reads w)
    {t : Bilinear Y.H Y.H Y.H} (j : ∀ x y z, Y.eval.val (t.val x y) z = w.val (Y.eval.val x z) y) :
    Complete t := by
  intro G H a b l m v
  have c := Rational.clear_output (OneCircle.dual_clear Y C.divisible) v
  obtain ⟨A,f,i,k,r⟩ := Rational.quotient a
  obtain ⟨D,g,p,s,n⟩ := Rational.quotient b
  obtain ⟨z,e⟩ := Rational.descend f v (fun _ _ u => c _ _ (.inl u))
  obtain ⟨u,y⟩ := Rational.descend g (Rational.flip z) (by
    intro x t h
    obtain ⟨t,rfl⟩ := f.onto t
    exact (e t x).trans (c t x (.inr h)))
  obtain ⟨q,o,h⟩ := on_clear C B Y h j i p r n
    (IU16410.ZFCModel.trans k l) (IU16410.ZFCModel.trans s m) (Rational.flip u)
  exact ⟨Summands.compose f.toArrow q,Summands.compose g.toArrow o,
    fun x t => (h _ _).trans ((y t (f.val x)).trans (e x t))⟩
end Character
end Interval
end IU1636.Relative
