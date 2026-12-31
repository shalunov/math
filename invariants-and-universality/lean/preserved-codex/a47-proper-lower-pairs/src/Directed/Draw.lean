import Directed.Precision
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Design
variable {d : Design M} {I D₀ : M.obj} {F : Obs M} {f₀ g₀ : Γ → M.obj}

/-- Raw requirements for one chart draw at one base. All predicates
here are defined on tapes, without using either pair decoder. -/
def Visit (d : Design M) (J : Real M → M.obj) (F : Obs M)
    (Q B W R Z : Real M) :=
  maskPlan Q B W ∧ MartinLof (join B R) Z ∧ ∀ k,
    let s := d.seed B R Z
    Transfer J F B (leftAt s k) ∧ Transfer J F B (d.rightAt s k) ∧
    Inverse.ready Q B (share (fstTape W) (sndTape W) (ev k)) (leftAt s k) ∧
    Inverse.ready Q B (share (fstTape W) (sndTape W) (S (ev k))) (d.rightAt s k)

theorem visitD {r w : Γ → Real M} (d : Design M) (g : DegreeMap J) (q : Coded F)
    (Q : Real M) (b : RV A x) (m : RV A w) (a : RV A r) (v : RV A z) :
    D A (fun t => d.Visit J F Q (x t) (w t) (r t) (z t)) := by
  apply (maskPlanD Q b m).and
  apply (mlD (b.join a) v).and
  apply D.allN
  let k := Num.norm (V.last A)
  let l := Program.readoutD a.up (Num.const d.bits)
  let c := Program.readoutD v.up (Num.const d.bits)
  let e := Program.readoutD (b.up.join (l.join c)) (Num.const d.main)
  let X := b.up.join (permD l c k)
  let Y := b.up.join (permD l e k)
  apply (transferD g q.same b.up X).and
  apply (transferD g q.same b.up Y).and
  exact (readyAtD Q b.up (shareD (fstD m.up) (sndD m.up) (k.add k)) X).and
    (readyAtD Q b.up (shareD (fstD m.up) (sndD m.up) (k.add k).s) Y)

theorem Visit.good (u : d.Visit J F Q B W R Z) (a : d.Alphabet B R) :
    d.Good J F R (d.seed B R Z) := by
  obtain ⟨t,x,v,w⟩ := a Z u.2.1
  exact ⟨t,x,v,w,fun k => (u.2.2 k).1,fun k => (u.2.2 k).2.1⟩

theorem Visit.prepared (u : d.Visit J F Q (entry M I i) (entry M D₀ i) R Z) :
    d.Prepared Q I D₀ R Z i :=
  fun k => (u.2.2 k).2.2

theorem visit_all (ad : AD M) (g : DegreeMap J) (q : Coded F)
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (p : Plans J Q I D₀ n)
    (st : ∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i))
    (m : ∀ i, i < n → d.Marginals (entry M I i) R) :
    AE (fun Z => ∀ i, i < n → d.Visit J F Q (entry M I i) (entry M D₀ i) R Z) := by
  apply all_fair ad
  · exact fun i z => (i.lt (Num.const _)).imp
      (d.visitD g q Q (entryD (V.const I) i) (entryD (V.const D₀) i) (RV.const R) z)
  intro i
  by_cases e : i < n
  · have u := both_marginals ad g q.same f (st i e) (m i e)
    apply (((random_ae (join (entry M I i) R)).both u).both (prepared ad p m)).mono
    rintro Z ⟨⟨a,b⟩,c⟩ _
    exact ⟨(p i e).2,a,fun k => ⟨(b k).1,(b k).2,c i e k⟩⟩
  exact certain fun _ h => (e h).elim
end Design

end Directed
