import NormalizedAnnihilate1636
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
namespace Normalized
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
variable {q' : Cosets.Quot K' H} {f' : Arrow G H}
variable {N' : Sparse.Sum H I} {QI : Presentation V I}
  {PB : Presentation V B'.H.carrier} {PN : Presentation V N'.H.carrier}
variable {f : Point G → Point H}
variable {B : Sparse.Sum R.F I} {N : Sparse.Sum R.K I}
  {PB' : Presentation V B.H.carrier} {PN' : Presentation V N.H.carrier}
variable {B₂' : Sparse.Sum R.F Y'.H.carrier} {N₂' : Sparse.Sum R.K Y'.H.carrier}
  {PB₂ : Presentation V B₂'.H.carrier} {PN₂ : Presentation V N₂'.H.carrier}
variable {A' : Twist (null G H)} {PA : Presentation V A'.H.carrier}
variable {T : Twist (null G B₂'.H)} {PT : Presentation V T.H.carrier}
variable {t : Bilinear B₂'.H B₂'.H D} {u : Bilinear G B₂'.H D} {e : Arrow N₂'.H G}
variable {z : Bilinear G B₂'.H D}

structure Extension (R : Resolution.Cover V) (Y : Dual R.K G) (w : Bilinear G G D)
    (P : Presentation V D.carrier) where
  H : GroupCode V
  swap : Abelian H
  Q : Presentation V H.carrier
  law : Law Q
  val : Bilinear H H D
  borel : val.Borel Q Q P
  embed : Arrow G H
  exact_val : ∀ s t, val.val (embed.val s) (embed.val t) = w.val s t
  letter : V.obj → Point R.F → Point H
  df : Coefficients letter
  linear : Preserves Y.H.carrier letter
  agree : ∀ y : Point Y.H, ∀ k, letter y.v (R.r.val k) = embed.val (Y.eval.val y k)

theorem enlargement (R : Resolution.Cover V) (Y : Dual R.K G)
    (g : Abelian G) (h : All G) (l : Law P₁) (b : w.Borel P₁ P₁ p')
    (d : Abelian D) (k : Law p') (v : BorelFunctions.Roots p') :
    Nonempty (Extension R Y w p') := by
  obtain ⟨P⟩ := Palette.present R.count R.K.unit_mem
  obtain ⟨F⟩ := Palette.present R.small R.F.unit_mem
  obtain ⟨Q,_,s⟩ := OneCircle.present Y R.count P l
  obtain ⟨B⟩ := direct_sum R.swap Y.H.carrier
  obtain ⟨N⟩ := direct_sum R.comm Y.H.carrier
  obtain ⟨U,r⟩ := layout Q F R.F.unit_mem B.carrier
  obtain ⟨W,m⟩ := layout Q P R.K.unit_mem N.carrier
  obtain ⟨e,j,f⟩ := evaluation (N₂':=N) g l s m
  obtain ⟨c⟩ := Resolution.choices R h
  obtain ⟨u,z,t,ub,zb,tb,a,o⟩ := blocks (N₂':=N) (B₂':=B) c g l s b d k v r f
  obtain ⟨T⟩ := twist (null G B.H) B.abelian
  obtain ⟨L,i⟩ := product T l (r.law B (Palette.law R.small F))
  obtain ⟨x⟩ := split (B:=B) (N:=N) T g l e r m i j
  obtain ⟨H,q,y,p⟩ := split_quotient (swap T g B.abelian) i.law x
  obtain ⟨Z,α,_,β⟩ := chart q i.law p
  obtain ⟨M,γ,δ⟩ := descend q β (square T w u z t d)
    (measurable T w u z t d k i b ub zb tb) (kill g d a o T)
  let c₀ := Summands.compose (first T) q.toArrow
  let c₁ := Summands.compose (last T) q.toArrow
  refine ⟨⟨H,y,Z,α,M,γ,c₀,fun x y => (δ _ _).trans (original T w u z t d x y),
    fun i x => c₁.val (B.atom i x),fun i x => c₁.df (B.atomD i x),
    fun i _ x y => by simp only [B.atom_mul,c₁.times],?_⟩⟩
  intro y k
  have n := graph_eq (B:=B) (N:=N) T g e q (N.atom y.v k)
  rw [inc,along_at,f] at n
  exact n
end Normalized
end Interval
end IU1636.Relative
