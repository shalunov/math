import ResolutionChoice1636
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
namespace Resolution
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
variable {R : Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}

namespace Choice
variable (c : Choice R G) (Y' : Dual R.K G) (w : Bilinear G G D)

def val (y : Point Y'.H) (s : Point G) (x : Point R.F) :=
  w.val s (Y'.eval.val y (c.get s x))

theorem df_val {i : 𝒳 → Point Y'.H} {s : 𝒳 → Point G} {x : 𝒳 → Point R.F}
    (a : DG 𝒞 i) (b : DG 𝒞 s) (d : DG 𝒞 x) :
    DG 𝒞 (fun z => c.val Y' w (i z) (s z) (x z)) :=
  w.df b (Y'.eval.df a (c.df b d))

theorem eval (y : Point Y'.H) {s : Point G} {x : Point R.F} {k : Point R.K}
    (a : Fits R s x k) :
    c.val Y' w y s x = w.val s (Y'.eval.val y k) :=
  agree Y' w y (c.ok _ _) a

theorem back (y : Point Y'.H) (s : Point G) (k : Point R.K) :
    c.val Y' w y s (R.r.val k) = w.val s (Y'.eval.val y k) := by
  obtain ⟨n,p,e,_⟩ := c.ok s 1
  exact c.eval Y' w y ⟨n,p,e,Cover.At.refl _ _ _⟩

def mixed (g : Abelian G) (y : Point Y'.H) : Bilinear G R.F D where
  val := c.val Y' w y
  df s x := c.df_val Y' w (DG.const _ _) s x
  left := by
    intro s t x
    obtain ⟨n,p,e,_⟩ := c.ok s x
    obtain ⟨m,q,f,_⟩ := c.ok t x
    obtain ⟨k,a⟩ := R.available (mul_pos p q) x
    have u : power s (n*m) = 1 := by rw [Exponents.mul,e,Exponents.unit]
    have v : power t (n*m) = 1 := by rw [mul_comm,Exponents.mul,f,Exponents.unit]
    have b : power (s*t) (n*m) = 1 := by rw [prod (g _ _),u,v,mul_one]
    rw [c.eval Y' w y ⟨_,mul_pos p q,b,a⟩,c.eval Y' w y ⟨_,mul_pos p q,u,a⟩,
      c.eval Y' w y ⟨_,mul_pos p q,v,a⟩,w.left]
  right := by
    intro s x z
    obtain ⟨n,p,e,_⟩ := c.ok s x
    obtain ⟨k,a⟩ := R.available p x
    obtain ⟨j,b⟩ := R.available p z
    rw [c.eval Y' w y ⟨_,p,e,a.prod b⟩,c.eval Y' w y ⟨_,p,e,a⟩,
      c.eval Y' w y ⟨_,p,e,b⟩,Y'.eval.right,w.right]

theorem test (l : Law P₁) (a : Family V Z A) {s : V.obj → Point G}
    (u : Sample P₁ Z A s) (x : Point R.F) (k : Point R.K) :
    Event V Z A (fun t => Fits R (s t) x k) := by
  have h := a.some (L₀:=fun i t => power (s t) (N.read V i).next = 1 ∧ R.At (N.read V i).next x k)
    (V.refl_bound V.omega)
    (fun i t => (IU16410.DP.eqG (internal_power (u.dg t) (DN.read i).next) (DG.const _ _)).both
      (R.atD (DN.read i).next (DG.const _ _) (DG.const _ _)))
    (fun _ _ => a.both (power_test l a u _) (constant a _))
  apply h.congr
  intro t _
  constructor
  · rintro ⟨i,_,b⟩
    exact ⟨_,N.pos (N.next_ne _),b⟩
  rintro ⟨n,b,h⟩
  obtain ⟨i,rfl⟩ := n.pred.resolve_left b.ne'
  exact ⟨_,i.nat,by rwa [N.read_val]⟩
end Choice
end Resolution
end Interval
end IU1636.Relative
