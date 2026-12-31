import Edge.Rigid.Independent
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

open Directed.Design
open RR.Internal.Reading
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic)
variable {X Y E O L : Real M} {α : Fn M}
variable {x₀ y₀ z₀ : Γ → Real M}
set_option maxHeartbeats 300000

open Directed
namespace Task
variable (T : Task M)

def sizeFor (r : N M) := S (cp r T.prime)

def scopedAt (r s : N M) (R Z Y U V : Real M) :=
  let X := T.oracle (draws Z)
  let W := T.oracle (T.image (draws R) (draws Z))
  T.matchAt X W R Y U V ∧ writes T.e (join T.P R) s (T.sizeFor r) Y ∧
    writes T.l X s (T.sizeFor r) U ∧ writes T.m W s (T.sizeFor r) V

def kept (r s : N M) (R Z : Real M) :=
  NonDyadic R ∧ mismatch T.B T.n T.t T.i (draws R) (draws Z) ∧
  ∃ Y U V, T.scopedAt r s R Z Y U V

theorem scopedD {R Z Y U V : Γ → Real M} (r : N M) (s : Num A p)
    (x : RV A R) (z : RV A Z) (y : RV A Y) (u : RV A U) (v : RV A V) :
    D A (fun w => T.scopedAt r (p w) (R w) (Z w) (Y w) (U w) (V w)) := by
  let a := expandD (letters M) x
  let b := expandD (letters M) z
  let c := tailV a b T.B T.i T.j
  let o := RV.const (A:=A) T.O
  let h := RV.const (A:=A) T.B
  exact (T.matchD (T.oracleD b) (T.oracleD c) x y u v).and
    ((LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) y (Num.const _) s x).and
      ((LeastPredecessor.Internal.trialD (Num.const _) (o.join (h.join (asNameD b))) u
        (Num.const _) s (RV.const _)).and
        (LeastPredecessor.Internal.trialD (Num.const _) (o.join (h.join (asNameD c))) v
          (Num.const _) s (RV.const _))))

theorem keptD (r : N M) (s : Num A p) (x : RV A x₀) (z : RV A y₀) :
    D A (fun w => T.kept r (p w) (x₀ w) (y₀ w)) := by
  apply (ndR x).and
  apply (mismatchD (expandD (letters M) x) (expandD (letters M) z) _ _ _ _).and
  apply D.exR
  apply D.exR
  apply D.exR
  exact T.scopedD r s.up.up.up x.up.up.up z.up.up.up
    (RV.view (V.last A)).up.up (RV.view (V.last A.up)).up (RV.view (V.last A.up.up))

theorem sustained (ad : AD M) (r t : N M) : ∃ s, Thin
    (fun X => ¬(T.event X → T.kept r s (fstTape X) (sndTape X))) t := by
  apply eventual_all (P:=fun s X => T.event X → T.kept r s (fstTape X) (sndTape X)) ad
  · exact fun i x => (T.eventR x).imp (T.keptD r i (fstD x) (sndD x))
  · intro i j u X h a
    obtain ⟨b,c,Y,U,V,z,f,g,l⟩ := h a
    exact ⟨b,c,Y,U,V,z,f.grow u,g.grow u,l.grow u⟩
  intro X
  by_cases e : T.event X
  · obtain ⟨b,c,Y,U,V,z⟩ := e
    obtain ⟨i,h⟩ := Runs.prefix z.1 (T.sizeFor r)
    obtain ⟨j,p⟩ := Runs.prefix z.2.2.1 (T.sizeFor r)
    obtain ⟨k,v⟩ := Runs.prefix z.2.2.2.1 (T.sizeFor r)
    exact ⟨plus i (plus j k),fun _ => ⟨b,c,Y,U,V,z,h.grow (leP _ _),
      p.grow (ll (leP _ _) (leQ _ _)),v.grow (ll (leQ _ _) (leQ _ _))⟩⟩
  exact ⟨0,fun q => (e q).elim⟩
end Task
end Edge.Rigid
