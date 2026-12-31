import MartinLR.Transfer.ScoreFormula
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}

open MartinLR.Hyp Pool Hierarchy
open Visits.Book.Slots.Forecast.Numeric
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}

namespace Selection
variable {I H J : Γ → N M} {R S T' U' : Γ → Real M} {W : Γ → Fn M}
variable {h : Full K} {z₀ : Real M} {q : N M} {Y : Real M}

def Tree (e : N M) (x z : Real M) := ∀ n, ¬Out x e (Cyl z n) 0

theorem treeD (e : Num A I) (x : RV A R) (z : RV A T') :
    IU823FO.D A (fun t => Tree (I t) (R t) (T' t)) :=
  IU823FO.D.allN (IU8114.Program.evalD x.up e.up (cylD z.up (Num.norm (V.last A))) (Num.const _)).neg

theorem markD (e : Num A I) (x : RV A R) (z : RV A T') :
    IU823FO.D A (fun t => Marks.Minimum (joined K) (Tree (I t) (R t)) (T' t)) := by
  apply (treeD e x z).and
  apply IU823FO.D.allN;apply IU823FO.D.allR
  let i := (Num.norm (V.last A)).up
  let y := RV.view (V.last A.up)
  apply (treeD e.up.up x.up.up y).imp
  apply IU823FO.D.imp
  · apply IU823FO.D.allN
    let j := Num.norm (V.last A.up.up)
    exact (ltD (RV.const _) j i.up).imp
      ((IU821FO.bitD z.up.up.up j).eq (IU821FO.bitD y.up j))
  exact ((IU821FO.bitD z.up.up i).eq (Num.const _)).imp ((IU821FO.bitD y i).eq (Num.const _))

theorem tree_index (a : Marks.RandomMark x (joined K) z) :
    ∃ e, Marks.Minimum (joined K) (Tree e x) z := by
  obtain ⟨_,P,⟨g,l,t⟩,m⟩ := a
  obtain ⟨e,v⟩ := Finite.compile l
  have r : Tree e x=P := by
    funext y
    apply propext
    simp only [Tree,v _ _,t]
  exact ⟨e,by rw [r];exact m⟩

def Failures (h : Full K) (D T : Real M) (a : Fn M) :=
  ∀ b, ∃ i, b<i ∧ Defect (order h) a D T i

def Part (h : Full K) (phase : Prop) (Y D T : Real M) (a : Fn M) :=
  if phase then Failures h D T a else Tested h a ∧ Scores K Y D T a

def Collection (h : Full K) (phase : Prop) (i : N M) (x A : Real M) :=
  ∃ u t D, Marks.Minimum (joined K) (Tree (lo i) x) (join u t) ∧
    MartinLof x (join u t) ∧ TLe D A ∧
    ∃ a, Inside a ∧ Implements (join x u) (hi i) a ∧ Part h phase (join x u) D t a

theorem partD (h : Full K) (phase : Prop) (x : RV A R) (g : RV A T') (t : RV A U') (a : FnV A W) :
    IU823FO.D A (fun z => Part h phase (R z) (T' z) (U' z) (W z)) := by
  by_cases b : phase
  · simp only [Part,ite_eq_left b]
    apply IU823FO.D.allN;apply IU823FO.D.exN
    let j := Num.norm (V.last A.up)
    apply (((Num.norm (V.last A)).up).lt j).and
    apply IU823FO.D.exN
    let i := Num.norm (V.last A.up.up)
    let y := (a.up.up.call j).up
    exact Codes.missD (order h) j.up i (y.hi.look (i.cp (cylD g.up.up.up y.lo))) t.up.up.up
  simp only [Part,ite_eq_right b]
  exact (testedD h a).and (scoresD a x g t)

theorem collectionD (h : Full K) (phase : Prop)
    {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M} {R S : Γ → Real M}
    (i : Num A I) (x : RV A R) (y : RV A S) :
    IU823FO.D A (fun t => Collection h phase (I t) (R t) (S t)) := by
  apply IU823FO.D.exR;apply IU823FO.D.exR;apply IU823FO.D.exR
  let u := (RV.view (V.last A)).up.up
  let v := (RV.view (V.last A.up)).up
  let d := RV.view (V.last A.up.up)
  let f := FnV.rd (V.last A.up.up.up)
  let w := x.up.up.up.join u
  apply (markD (K:=K) i.lo.up.up.up x.up.up.up (u.join v)).and
  apply (mlD x.up.up.up (u.join v)).and
  apply (IU823FO.D.TLe d y.up.up.up).and
  apply exF
  exact (implD w.up i.hi.up.up.up.up f).and (partD h phase w.up d.up v.up f)
end Selection
end Reports
end MartinLR.Transfer
