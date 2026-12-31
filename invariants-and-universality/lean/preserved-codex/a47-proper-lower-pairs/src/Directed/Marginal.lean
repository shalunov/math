import Directed.Rectangle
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

/-- A fair-bit realization of a digit marginal. The open-set condition
is on the decoded bits. It involves neither labels nor observations. -/
def Marginal (unroll : N M) (Y : Real M → Real M) :=
  AE (fun Z => degree (Y Z) = degree (Program.readout (Y Z) unroll)) ∧
  ∀ U k, Bound U k → Thin (fun Z => OpenAt U k (Program.readout (Y Z) unroll)) k

theorem Marginal.pull {F : Real M → Prop} {Y : Real M → Real M}
    (m : Marginal k Y) (v : AE F) :
    AE (fun Z => F (Program.readout (Y Z) k)) := by
  intro j
  obtain ⟨U,a,h⟩ := v j
  exact (m.2 U j a).sub fun _ e => h _ e

def Transfer (J : Real M → M.obj) (F : Obs M) (B X : Real M) :=
  J X = J B ∧ Same (F X) (F B)

variable {F : Obs M}

theorem from_marginal (g : DegreeMap J) (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    {Y : Real M → Real M} (m : Marginal k Y)
    (w : StableLabel J B ∧ StableAt F B) :
    AE (fun Z => Transfer J F B (join B (Y Z))) := by
  apply (m.1.both (m.pull (w.1.both w.2))).mono
  rintro Z ⟨e,a,b⟩
  have t := join_eq_degree (rfl : degree B = degree B) e
  exact ⟨(g.2.2 _ _ t).trans a,(f _ _ t).trans b⟩

theorem transferD (g : DegreeMap J) (d : BiRegion M (fun x y => Same (F x) (F y)))
    (a : RV A x) (b : RV A y) : D A (fun z => Transfer J F (x z) (y z)) :=
  ((g.1.graph b).eq (g.1.graph a)).and (d b a)

namespace Design
variable {d : Design M} {I : M.obj}

def Marginals (d : Design M) (B R : Real M) :=
  (∀ i, Marginal d.unroll (fun Z => perm (d.seed B R Z).label (d.seed B R Z).chart i)) ∧
  (∀ j, Marginal d.unroll (fun Z => perm (d.seed B R Z).label (d.right (d.seed B R Z)) j))

theorem both_marginals (ad : AD M) (g : DegreeMap J)
    (q : BiRegion M (fun x y => Same (F x) (F y)))
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (b : StableLabel J B ∧ StableAt F B) (t : d.Marginals B R) :
    AE (fun Z => ∀ i,
      Transfer J F B (leftAt (d.seed B R Z) i) ∧ Transfer J F B (d.rightAt (d.seed B R Z) i)) := by
  apply all_fair ad
  · intro Γ A i x a y
    let u := RV.const (A:=A) B
    let r := RV.const (A:=A) (Program.readout R d.bits)
    let c := Program.readoutD y (Num.const d.bits)
    let v := Program.readoutD (u.join (r.join c)) (Num.const d.main)
    exact (transferD g q u (u.join (permD r c a))).and (transferD g q u (u.join (permD r v a)))
  intro i
  exact (from_marginal g f (t.1 i) b).both (from_marginal g f (t.2 i) b)

/-- Genuine chart requirements at a random tape. No degree, record
success, observation, or comparison between endpoints is part of this
condition. -/
def Alphabet (d : Design M) (B R : Real M) :=
  ∀ Z, MartinLof (join B R) Z →
    let s := d.seed B R Z
    Nonempty (d.Chart s) ∧ d.Valid s ∧ d.root s = R ∧ d.Active s

theorem common_draw (ad : AD M) (g : DegreeMap J)
    (q : BiRegion M (fun x y => Same (F x) (F y)))
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (st : ∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i))
    (a : ∀ i, i < n → d.Alphabet (entry M I i) R)
    (t : ∀ i, i < n → d.Marginals (entry M I i) R) :
    AE (fun Z => ∀ i, i < n → d.Good J F R (d.batch I R Z i)) := by
  let L := fun i Z => i < n → MartinLof (join (entry M I i) R) Z ∧
    ∀ k, Transfer J F (entry M I i) (leftAt (d.batch I R Z i) k) ∧
      Transfer J F (entry M I i) (d.rightAt (d.batch I R Z i) k)
  have u : ChoiceDef M L := by
    intro Γ A i x b y
    let w := entryD (V.const I) b
    apply (b.lt (Num.const n)).imp
    apply (mlD (w.join (RV.const R)) y).and
    apply D.allN
    let k := Num.norm (V.last A)
    let p := RV.const (A:=A.up) (Program.readout R d.bits)
    let c := Program.readoutD y.up (Num.const d.bits)
    let v := Program.readoutD (w.up.join (p.join c)) (Num.const d.main)
    exact (transferD g q w.up (w.up.join (permD p c k))).and
      (transferD g q w.up (w.up.join (permD p v k)))
  have v (i) : AE (L i) := by
    by_cases l : i < n
    · exact ((random_ae (join (entry M I i) R)).both
        (both_marginals ad g q f (st i l) (t i l))).mono fun _ e _ => e
    exact certain fun _ e => (l e).elim
  apply (all_fair ad u v).mono
  intro Z w i e
  obtain ⟨r,u⟩ := w i e
  obtain ⟨h,b,v,c⟩ := a i e Z r
  exact ⟨h,b,v,c,fun k => (u k).1,fun k => (u k).2⟩
end Design
end Directed
