import GuestTrace1636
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

theorem match_kernel (E : Extension R Y' w p') (B : Sparse.Sum R.F I)
    (U : Sparse.Sum R.L.H I)
    (q : Cosets.Quot (f.image (whole G)) T') (i : Function.Injective f.val)
    (l : Arrow U.H T') (r : Arrow B.H H)
    (h : ∀ x, q.val (r.val x) = l.val ((along B U R.q.toArrow).val x)) :
    ∃ z : Arrow B.H E.H, ∀ x y, (along B U R.q.toArrow).val x = 1 →
      r.val x = f.val y → z.val x = E.embed.val y := by
  obtain ⟨N⟩ := direct_sum R.comm I
  obtain ⟨p,b⟩ := into q i (Summands.compose (Normalized.inc B N) r) (by
    intro x
    change q.val (r.val _) = _
    rw [h,vanishes,l.one])
  obtain ⟨z,t⟩ := trace B N E p
  refine ⟨z,?_⟩
  intro x y a e
  let k := Normalized.cut B N x
  have c : (Normalized.inc B N).val k = x := image B N U x a
  have u : f.val (p.val k) = r.val ((Normalized.inc B N).val k) := b k
  rw [c,e] at u
  exact (congrArg z.val c.symm).trans ((t k).trans (congrArg E.embed.val (i u)))

theorem combine (E : Extension R Y' w p') (B : Sparse.Sum R.F I)
    (U : Sparse.Sum R.L.H I) (a : Abelian H)
    (q : Cosets.Quot (f.image (whole G)) T') (i : Function.Injective f.val)
    (p : Arrow W' U.H) (j : Arrow W' H) (l : Arrow U.H T')
    (h : ∀ x, l.val (p.val x) = q.val (j.val x)) :
    ∃ z : Arrow W' E.H, ∀ x y, p.val x = 1 → j.val x = f.val y → z.val x = E.embed.val y := by
  obtain ⟨r,b⟩ := raise R B U a q l
  obtain ⟨z,c⟩ := match_kernel E B U q i l r b
  let t := along B U R.q.toArrow
  let S (x : Point W') (u : Point E.H) := ∃ y v, t.val y = p.val x ∧
    r.val y * f.val v = j.val x ∧ z.val y * E.embed.val v = u
  have d : Formula S := by
    intro _ _ _ _ x u
    apply IU16410.DP.exG
    apply IU16410.DP.exG
    exact (IU16410.DP.eqG (t.df (DG.read DF.here1)) (p.df x.up.up)).both
      ((IU16410.DP.eqG ((r.df (DG.read DF.here1)).mul (f.df (DG.read (DF.here _))))
        (j.df x.up.up)).both (IU16410.DP.eqG
          ((z.df (DG.read DF.here1)).mul (E.embed.df (DG.read (DF.here _)))) u.up.up))
  have u : Plane S := by
    refine ⟨⟨1,1,by rw [t.one,p.one],by rw [r.one,f.one,j.one,mul_one],
      by rw [z.one,E.embed.one,mul_one]⟩,?_,?_⟩
    · rintro x _ m _ ⟨y,v,o,k,rfl⟩ ⟨s,n,α,β,rfl⟩
      exact ⟨y*s,v*n,by rw [t.times,p.times,o,α],
        by rw [r.times,f.times,j.times,←k,←β,mul_assoc,mul_assoc,
          ←mul_assoc (r.val s),a (r.val s),mul_assoc],
        by rw [z.times,E.embed.times,mul_assoc,mul_assoc,
          ←mul_assoc (z.val s),E.swap (z.val s),mul_assoc]⟩
    rintro x _ ⟨y,v,o,k,rfl⟩
    exact ⟨y⁻¹,v⁻¹,by rw [t.inverse,p.inverse,o],
      by rw [r.inverse,f.inverse,j.inverse,←k,mul_inv_rev,a],
      by rw [z.inverse,E.embed.inverse,mul_inv_rev,E.swap]⟩
  have k : Single S := by
    rintro _ ⟨y,v,o,e,rfl⟩
    rw [p.one] at o
    rw [j.one] at e
    have m : r.val y = f.val v⁻¹ := by rw [f.inverse];exact eq_inv_of_mul_eq_one_left e
    rw [c y _ o m,E.embed.inverse,inv_mul_cancel]
  have m (x) : Defined S x := by
    obtain ⟨y,n⟩ := onto B U (p.val x)
    have e := (b y).trans ((congrArg l.val n).trans (h x))
    obtain ⟨v,_,o⟩ := (q.eq_iff _ _).mp e.symm
    exact ⟨_,y,v,n,by rw [o,a,inv_mul_cancel_right],rfl⟩
  obtain ⟨s,e⟩ := total d u k m
  exact ⟨s,fun x y v n => e x _ ⟨1,y,t.one.trans v.symm,by rw [r.one,one_mul,n],
    by rw [z.one,one_mul]⟩⟩
end Guest
end Interval
end IU1636.Relative
