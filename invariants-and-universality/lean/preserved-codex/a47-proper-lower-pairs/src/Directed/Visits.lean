import Directed.Concrete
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

open Design
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M}

theorem Fair.transfer_ready {Y₀ : Real M → Real M} (m : Fair k Y₀) (g : DegreeMap J)
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (s : StableLabel J B ∧ StableAt F B) (p : lowerPlan J Q B U V) (i : N M) :
    AE (fun Z => Transfer J F B (join B (Y₀ Z)) ∧
      Inverse.ready Q B (share U V i) (join B (Y₀ Z))) := by
  apply (m.1.both (m.pull ((s.1.both s.2).both (p.marginal i)))).mono
  rintro Z ⟨a,⟨b,c⟩,y⟩
  have e := join_congr B a
  exact ⟨⟨(g.2.2 _ _ e).trans b,(f _ _ e).trans c⟩,readyClosed Q B _ _ _ e.symm y⟩

theorem actual_visit (ad : AD M) (g : DegreeMap J) (q : Coded F)
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (p : lowerPlan J Q B (fstTape W) (sndTape W))
    (s : StableLabel J B ∧ StableAt F B) (r : MartinLof P R) :
    AE ((design M).Visit J F Q B W R) := by
  have y := (actual_channel ad r B).2
  let d := design M
  let K := fun i Z =>
    let σ := d.seed B R Z
    Transfer J F B (leftAt σ i) ∧ Transfer J F B (d.rightAt σ i) ∧
    Inverse.ready Q B (share (fstTape W) (sndTape W) (ev i)) (leftAt σ i) ∧
    Inverse.ready Q B (share (fstTape W) (sndTape W) (S (ev i))) (d.rightAt σ i)
  have h : ChoiceDef M K := by
    intro Γ A i z k t
    let b := RV.const (A:=A) B
    let l := RV.const (A:=A) (Program.readout R d.bits)
    let c := Program.readoutD t (Num.const d.bits)
    let u := Program.readoutD (b.join (l.join c)) (Num.const d.main)
    let x := b.join (permD l c k)
    let v := b.join (permD l u k)
    let w := RV.const (A:=A) W
    exact (transferD g q.same b x).and ((transferD g q.same b v).and
      ((readyAtD Q b (shareD (fstD w) (sndD w) (k.add k)) x).and
       (readyAtD Q b (shareD (fstD w) (sndD w) (k.add k).s) v)))
  have t (i) : AE (K i) := by
    apply (((y.1 i).transfer_ready g f s p (ev i)).both
      ((y.2 i).transfer_ready g f s p (S (ev i)))).mono
    exact fun _ a => ⟨a.1.1,a.2.1,a.1.2,a.2.2⟩
  exact ((random_ae (join B R)).both (all_fair ad h t)).mono fun _ e => ⟨p.2,e.1,e.2⟩

theorem shared_visit (ad : AD M) (g : DegreeMap J) (q : Coded F)
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (p : Plans J Q I D₀ n)
    (st : ∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i))
    (r : MartinLof P R) :
    AE (fun Z => ∀ i, i < n → (design M).Visit J F Q (entry M I i) (entry M D₀ i) R Z) := by
  apply all_fair ad
  · exact fun i z => (i.lt (Num.const _)).imp
      ((design M).visitD g q Q (entryD (V.const I) i) (entryD (V.const D₀) i) (RV.const R) z)
  intro i
  by_cases h : i < n
  · exact (actual_visit (W:=entry M D₀ i) ad g q f (p i h) (st i h) r).mono fun _ t _ => t
  exact certain fun _ e => (h e).elim

end Product

end Directed
