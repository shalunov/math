import Directed.MarginalLaw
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
variable {d : Design M} {E L D₀ : Real M → Prop}

theorem base_labels (ad : AD M) (g : DegreeMap J) (t : StableLabel J B) (m : d.Marginals B R) :
    AE (fun Z => ∀ k, J (leftAt (d.seed B R Z) k) = J B ∧ J (d.rightAt (d.seed B R Z) k) = J B) := by
  apply all_fair ad
  · intro Γ A i y a b
    let l := Program.readoutD (RV.const (A:=A) R) (Num.const d.bits)
    let c := Program.readoutD b (Num.const d.bits)
    let u := RV.const (A:=A) B
    let r := Program.readoutD (u.join (l.join c)) (Num.const d.main)
    exact ((g.1.graph (u.join (permD l c a))).eq (g.1.graph u)).and
      ((g.1.graph (u.join (permD l r a))).eq (g.1.graph u))
  exact fun i => ((m.1 i).base g t).both ((m.2 i).base g t)

/-- The raised oracle contains the old base as redundant information.
This keeps the old chart accessible while the new marginal is calculated
at V. The report still names the unraised vertices. -/
def Raised (d : Design M) (J : Real M → M.obj) (P C B R V Z : Real M)
    (i j : N M) (L D₀ E : Real M → Prop) :=
  let s := d.seed B R Z
  let X := join V (leftAt s i)
  let W := join V (d.rightAt s j)
  L X ∧ D₀ W ∧ Edge J C (join P R) X W ∧ E (d.outputs B R i j Z).pack ∧
    (d.Alarm P X W s ∨ d.Common s i j ∨
      d.Original J P C s i j ∧ d.decode J P C X W = some (d.outputs B R i j Z))

theorem elevated (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (p : TLe C B) (b : TLe B V) (r : Root J P B R) (t : J B = J V)
    (s : StableLabel J B) (u : StableLabel J V)
    (a : d.Alphabet B R) (m : d.Marginals B R)
    (l : Saturated L) (z : Saturated D₀) (v : extensionLaw V L) (w : extensionLaw V D₀)
    (e : Region M E) (q : d.eta B R E) (i j : N M) :
    AE (fun Z => d.Raised J P C B R V Z i j L D₀ E) := by
  have f := (random_ae (join B R)).both (base_labels ad g s m)
  have y := ((m.1 i).label g u b).both ((m.2 j).label g u b)
  have x := ((m.1 i).extension l v b).both ((m.2 j).extension z w b)
  apply ((f.both y).both (x.both ((d.eta_iff ad e).mp q i j))).mono
  rintro Z ⟨⟨⟨k,c⟩,α,β⟩,⟨δ,γ⟩,o⟩
  let σ := d.seed B R Z
  obtain ⟨tab,valid,root,act⟩ := a Z k
  have hc : d.Coherent J P σ := ⟨by rw [root];exact r,fun i => (c i).1,fun j => (c j).2⟩
  have eq : d.outputs B R i j Z = d.report σ i j :=
    congrArg (fun v => {d.report σ i j with root := v}) root.symm
  have out := (Classical.choice tab).raised_read ad h valid p act hc
    (α.trans (t.symm.trans (c i).1.symm)) (β.trans (t.symm.trans (c j).2.symm))
  dsimp only at out
  rw [root] at out
  exact ⟨δ,γ,out.1,o,out.2.imp_right (fun m => m.imp_right (fun d => ⟨d.1,by rw [eq];exact d.2⟩))⟩

/-- Joint full-event calculation. First draw Y over V and permit all
successful computations of B at that oracle. The second tape is then
drawn at fixed B, R and ordered indices. The old base and higher
oracles need not have independent leading names. -/
theorem conditional_experiment (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (p : TLe C V) (a : d.LocalChart J P C)
    (l : Saturated L) (z : Saturated D₀) (u : Region M L) (v : Region M D₀)
    (f : extensionLaw V L) (t : extensionLaw V D₀)
    (e : Region M E) (q : d.persistent J P C V E) :
    AE (fun Y => ∀ B, TLe B (join V Y) → TLe C B → J B = J V →
      ∀ R, Root J P B R → ∀ i j, AE (fun Z =>
        d.Raised J P C B R (join V Y) Z i j L D₀ E)) := by
  apply (((a.1 V p).both q).both ((extension_twice ad u l f).both (extension_twice ad v z t))).mono
  rintro Y ⟨⟨k,b⟩,m,n⟩ B x y w R r i j
  obtain ⟨α,β⟩ := a.2 B R y r
  exact elevated ad g h y x r (w.trans k.symm) (a.1 B y) (a.1 _ (p.trans (join_l _ _))) α β
    l z m n e (b B x y w R r) i j
end Design

end Directed
