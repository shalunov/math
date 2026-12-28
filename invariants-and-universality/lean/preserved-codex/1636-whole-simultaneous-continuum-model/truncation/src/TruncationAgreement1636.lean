import TruncationRoots1636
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
namespace Truncation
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
open Residue (multiples)
open Summands (Compatible)
variable {q' : Cosets.Quot (multiples G (n'*n')) H} {b : Point H}

theorem induced (q : Cosets.Quot (multiples G (n'*n')) H)
    (f : Arrow G D) (a : ∀ x, power (f.val x) n' = 1) :
    ∃ t : Arrow H D, ∀ x, t.val (q.val x) = f.val x := by
  have e (x) : f.val (q.sectionAt (q.val x)) = f.val x :=
    Residue.factor q f (fun x => by rw [Exponents.mul,a,Exponents.unit]) _ _ (q.back _)
  refine ⟨⟨fun y => f.val (q.sectionAt y),fun d => f.df (q.lift_df d),?_⟩,e⟩
  intro x y
  obtain ⟨x,rfl⟩ := q.onto x
  obtain ⟨y,rfl⟩ := q.onto y
  rw [←q.times,e,e,e,f.times]

def add (d : Abelian D) (p r : Arrow H D) (n : V.N) : Arrow H D where
  val x := p.val x * power (r.val x) n
  df h := (p.df h).mul (internal_power (r.df h) (DN.const _ _))
  times x y := by
    rw [p.times,r.times,prod (d _ _),mul_assoc,mul_assoc,←mul_assoc (p.val y),d (p.val y),mul_assoc]

theorem agree (q : Cosets.Quot (multiples G (n'*n')) H)
    (p : Arrow H G) (g : Abelian H) (d : Abelian D) (v : Divisible D)
    (u : 0 < n') (f : Arrow G D) (l : ∀ x, power (f.val x) n' = 1)
    (s : Basis (whole H) I) (a : ∀ x, part H I x → Approx q x (p.val x))
    (x : Point G) (b : power x n' = 1) : f.val (p.val (q.val x)) = f.val x := by
  obtain ⟨r,t⟩ := correcting q f p g d v u l s a
  obtain ⟨y,e⟩ := induced q f l
  have w (z : Point H) (i : part H I z) :
      (add d (Summands.compose p f) r n').val z = y.val z :=
    (t z i).2.symm.trans (by rw [←e,q.back])
  have h := Heisenberg.same s _ _ w (q.val x)
  change f.val (p.val _) * power (r.val _) n' = _ at h
  rw [←r.pow,←q.toArrow.pow,b,q.toArrow.one,r.one,mul_one,e] at h
  exact h

def Near (D : GroupCode V) (n : V.N) (p : Arrow G G) :=
  ∀ f : Arrow G D, (∀ x, power (f.val x) n = 1) →
    ∀ x, power x n = 1 → f.val (p.val x) = f.val x

theorem approximate (a : Abelian G) (d : Abelian D) (v : Divisible D) (u : 0 < n') :
    ∃ p : Arrow G G, Near D n' p ∧ ∀ x, power (p.val x) (n'*n') = 1 := by
  obtain ⟨H,q,g,_,e⟩ := Residue.quotient a (n'*n')
  obtain ⟨I,s⟩ := bounded_group g (mul_pos u u) e
  obtain ⟨p,t⟩ := Truncation.choose q a g e s
  refine ⟨Summands.compose q.toArrow p,fun f l => agree q p g d v u f l s t,?_⟩
  intro x
  change power (p.val _) _ = _
  rw [←p.pow,e,p.one]

end Truncation
end Interval
end IU1636.Relative
