import Edge.Rigid.Success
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
variable (D₁ : Task M)

def orig (R Z : Real M) := fresh (design M) D₁.O D₁.B D₁.P D₁.α
  D₁.i D₁.j D₁.n D₁.t D₁.e D₁.k D₁.l D₁.m D₁.E R Z

def event (X : Real M) := D₁.success (fstTape X) (draws (sndTape X))

theorem origD (r : RV A x₀) (z : RV A y₀) : D A (fun x => D₁.orig (x₀ x) (y₀ x)) := by
  let g := design M
  let b := RV.const (A:=A) D₁.B
  let h := Program.readoutD r (Num.const g.bits)
  let c := Program.readoutD z (Num.const g.bits)
  let t := b.join (h.join c)
  let v := Program.readoutD t (Num.const g.main)
  let l := (RV.const D₁.O).join (b.join (Directed.permD h c (Num.const D₁.i)))
  let w := (RV.const D₁.O).join (b.join (Directed.permD h v (Num.const D₁.j)))
  apply D.and
  · simp only [Directed.ask,RR.Internal.lo_le,ite_true]
    exact ((bitD t (Num.const _)).eq (Num.const _)).neg
  apply D.exR
  let Y := RV.view (V.last A)
  apply (atomD _ _ Y r.up).and
  apply (cleanR _ _ D₁.code Y).and
  apply D.exR
  apply D.exR
  let U := RV.view (V.last A.up)
  let T := RV.view (V.last A.up.up)
  exact (Program.implementsD (l.join (RV.const _)).up.up.up (Num.const _) U.up).and
    ((Program.implementsD (w.join (RV.const _)).up.up.up (Num.const _) T).and
      (Directed.differenceD (Num.const _) Y.up.up U.up T))

theorem eventR : Region M D₁.event :=
  fun x => D₁.successD (fstD x) (sndD x)

theorem transported (a : MartinLof O R) (b : MartinLof L Z) (h : D₁.orig R Z) :
    D₁.success R (Directed.Product.turn (letters M) (draws R) D₁.i (draws Z)) := by
  let g := letters M
  let d := design M
  obtain ⟨p,u,v,_⟩ := (concrete M).encoded a
  obtain ⟨r,w,y,_⟩ := (concrete M).encoded b
  change Inside (draws R) at p
  change Inside (draws Z) at r
  let S₀ := seedOf g D₁.B (draws R) (draws Z)
  have s : d.seed D₁.B R Z = S₀ := by
    simp only [Directed.Design.seed,d,Program.readout_exact v,Program.readout_exact y]
    rfl
  have o : d.right S₀ = output g D₁.B (draws R) (draws Z) :=
    Program.readout_exact ((concrete M).code.mult _ _ _ p r u w)
  change (let s := d.seed D₁.B R Z
          Directed.ask s D₁.n ≠ D₁.t ∧ ∃ Y, atom D₁.e D₁.P Y R ∧ clean D₁.e D₁.P D₁.α D₁.k Y ∧
            Directed.Trial (Directed.Difference D₁.prime Y) (join D₁.O (leftAt s D₁.i))
              (join D₁.O (d.rightAt s D₁.j)) D₁.l D₁.m D₁.E) at h
  rw [s] at h
  obtain ⟨e,Y,t,z,U,V,l,m,q⟩ := h
  refine ⟨random_nondyadic a,?_,Y,U,V,t,z,?_,?_,q⟩
  · unfold mismatch
    rw [turn_eq p,turn_eq p,spin_cancel,answer_ask g.projectPC p r _ (refl _)]
    exact e
  · unfold oracle asName
    rw [turn_name p r]
    exact l
  unfold oracle asName image tailAt
  rw [conditional_at p]
  unfold other
  rw [turn_name p (graph_exists ((translateD (letters M) D₁.B (FnV.fixed p) (FnV.fixed r)).call (Num.norm (IU823FO.V.root M))))]
  unfold rightAt at m
  rw [o] at m
  exact m

end Task

open Directed
namespace Task
variable (D₁ : Task M)

theorem independent (ad : AD M)
    (p : ¬AE (fun Z => AE (fun R => ¬D₁.orig R Z))) : ¬AE (fun X => ¬D₁.event X) := by
  intro h
  let G := fun Y => ¬D₁.orig (fstTape Y) (sndTape Y)
  have g : Region M G := fun x => (D₁.origD (fstD x) (sndD x)).neg
  apply p
  suffices AE G by
    apply (fubini_out true ad g this).mono
    intro Z e
    apply e.mono
    intro R
    simp only [G,FirstJump.Internal.Shifted.part,FirstJump.Internal.Shifted.weave,ite_true,fst_join,snd_join,imp_self]
  apply fubini_in false ad g
  have c : AE (fun R => AE (fun Z => ¬ D₁.success R (draws Z))) := by
    apply (fubini_out false ad (fun x => (D₁.eventR x).neg) h).mono
    intro R e
    apply e.mono
    intro Z
    simp only [event,FirstJump.Internal.Shifted.part,FirstJump.Internal.Shifted.weave,Bool.false_eq_true,ite_false,
      fst_join,snd_join,imp_self]
  apply (c.both (random_ae (blank M))).mono
  rintro R ⟨a,r⟩
  have b := Directed.Product.measure (F:=fun v => ¬ D₁.success R v) ad
    (left_transport (expand_inside (letters M) R) (letters M) D₁.i) a
  apply (b.both (random_ae (blank M))).mono
  rintro Z ⟨u,v⟩
  simp only [G,FirstJump.Internal.Shifted.part,FirstJump.Internal.Shifted.weave,Bool.false_eq_true,ite_false,fst_join,snd_join]
  exact fun z => u (D₁.transported r v z)
end Task
end Edge.Rigid
