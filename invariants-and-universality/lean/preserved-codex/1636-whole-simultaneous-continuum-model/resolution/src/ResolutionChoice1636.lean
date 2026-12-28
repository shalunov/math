import ResolutionResidue1636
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

def Fits (R : Cover V) (s : Point G) (x : Point R.F) (k : Point R.K) :=
  ∃ n : V.N, 0 < n ∧ power s n = 1 ∧ R.At n x k

theorem fitsD {s : 𝒳 → Point G} {x : 𝒳 → Point R.F} {k : 𝒳 → Point R.K}
    (a : DG 𝒞 s) (b : DG 𝒞 x) (c : DG 𝒞 k) :
    DP 𝒞 (fun u => Fits R (s u) (x u) (k u)) := by
  apply DP.exN
  apply DP.both (DP.ltN (DN.const _ _) (DN.read (DF.here _)))
  exact (IU16410.DP.eqG (internal_power a.up (DN.read (DF.here _))) (DG.const _ _)).both
    (R.atD (DN.read (DF.here _)) b.up c.up)

structure Choice (R : Cover V) (G : GroupCode V) where
  get : Point G → Point R.F → Point R.K
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {s : 𝒳 → Point G} {x : 𝒳 → Point R.F},
    DG 𝒞 s → DG 𝒞 x → DG 𝒞 (fun u => get (s u) (x u))
  ok : ∀ s x, Fits R s x (get s x)

theorem choices (R : Cover V) (t : All G) : Nonempty (Choice R G) := by
  obtain ⟨_,b⟩ := V.defineRel (cross V G.carrier R.F.carrier) R.K.carrier
    (fun z y => Fits R (Heisenberg.left G z) (Heisenberg.right R.F z) (Point.read R.K y))
    (fitsD (leftD DF.here1) (rightD DF.here1) (DG.read (DF.here _)))
  obtain ⟨f,m,e⟩ := select b (fun z _ => by
    obtain ⟨n,p,d⟩ := t (Heisenberg.left G z)
    obtain ⟨k,a⟩ := R.available p (Heisenberg.right R.F z)
    exact ⟨_,k.mem,by rw [Point.read_v];exact ⟨_,p,d,a⟩⟩)
  refine ⟨⟨TorsionPairs.eval R.K f,fun s x => TorsionPairs.evalD (DF.const _ _) s x,?_⟩⟩
  intro s x
  have a := e _ (pair_mem s.mem x.mem)
  rw [Heisenberg.left,Heisenberg.right,π₀_pair,π₁_pair,Point.read_v,Point.read_v,
    ←ev_map m (pair_mem s.mem x.mem)] at a
  exact a

variable (Y' : Dual R.K G) (w : Bilinear G G D)

theorem agree {s : Point G} (y : Point Y'.H) (a : Fits R s x₁ x₂) (b : Fits R s x₁ y₂) :
    w.val s (Y'.eval.val y x₂) = w.val s (Y'.eval.val y y₂) := by
  let q := Summands.compose (Residue.right Y'.eval y) (Residue.right w s)
  have h {n : V.N} {x z : Point R.K} (p : 0 < n) (e : power s n = 1)
      (u : R.At n x₁ x) (v : R.At n x₁ z) : q.val x = q.val z := by
    obtain ⟨k,d⟩ := u.compare v p
    apply mul_inv_eq_one.mp
    rw [←q.inverse,←q.times,d,q.pow]
    let l := Residue.left w (Y'.eval.val y k)
    change power (l.val s) n = 1
    rw [←l.pow,e,l.one]
  obtain ⟨n,p,e,u⟩ := a
  obtain ⟨m,r,f,v⟩ := b
  obtain ⟨k,t⟩ := R.available (mul_pos p r) x₁
  have b := h p e u t.lower
  rw [mul_comm n m] at t
  exact b.trans (h r f v t.lower).symm
end Resolution
end Interval
end IU1636.Relative
