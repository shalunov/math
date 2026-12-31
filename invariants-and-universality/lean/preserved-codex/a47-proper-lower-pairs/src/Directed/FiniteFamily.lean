import Directed.HandOff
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


namespace Labels
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}

/-- A model-finite unordered degree set presented by a single tape.
Only the set is a function of the input. The indexing and representatives
are local witnesses and need not be selected on the degree space. -/
def Presents (I : M.obj) (k : N M) (W : Real M) :=
  (∀ i, i < k → ∀ j, j < k → degree (column W i) = degree (column W j) → i = j) ∧
  (∀ d, M.mem d I ↔ ∃ i, i < k ∧ degree (column W i) = d)

def Family (J : Real M → M.obj) :=
  Field J ∧ (∀ X, ∃ k W, Presents (J X) k W) ∧
  ∀ X Y, degree X = degree Y → J X = J Y

theorem presentsD (h : IU823FO.V A v) (l : Num A p) (r : RV A x) :
    D A (fun w => Presents (v w) (p w) (x w)) := by
  apply D.and
  · apply D.allN
    let a := Num.norm (V.last A)
    apply D.imp (a.lt l.up)
    apply D.allN
    let b := Num.norm (V.last A.up)
    exact (b.lt l.up.up).imp
      (((V.degree (columnD r.up.up a.up)).eq (V.degree (columnD r.up.up b))).imp (a.up.eq b))
  apply D.all
  apply D.iff ((V.last A).mem h.up)
  apply D.exN
  let a := Num.norm (V.last A.up)
  exact (a.lt l.up.up).and ((V.degree (columnD r.up.up a)).eq (V.last A).up)

theorem Presents.member (r : Presents I k W) (a : i < k) :
    M.mem (degree (column W i)) I := (r.2 _).mpr ⟨_,a,rfl⟩

theorem Family.real (r : Family J) (h : M.mem D₀ (J X)) : ∃ Y, D₀ = degree Y := by
  obtain ⟨_,_,l⟩ := r.2.1 X
  obtain ⟨_,_,e⟩ := (l.2 _).mp h
  exact ⟨_,e.symm⟩

theorem every_degree (ad : AD M) {L : M.obj → Real M → Prop}
    (defL : ∀ {Γ : Type u} {A : Ctx M Γ} {v : Γ → M.obj} {x : Γ → Real M},
      IU823FO.V A v → RV A x → D A (fun w => L (v w) (x w)))
    (r : Presents I k W) (p : ∀ d, M.mem d I → AE (L d)) :
    AE (fun y => ∀ d, M.mem d I → L d y) := by
  let U := fun i y => i < k → L (degree (column W i)) y
  have d : ChoiceDef M U := fun i y =>
    (i.lt (Num.const k)).imp (defL (V.degree (columnD (RV.const W) i)) y)
  have u (i) : AE (U i) := by
    by_cases a : i < k
    · exact (p _ (r.member a)).mono fun _ h _ => h
    exact (random_ae W).mono fun _ _ z => (a z).elim
  apply (all_fair ad d u).mono
  intro y h d b
  obtain ⟨i,a,rfl⟩ := (r.2 _).mp b
  exact h i a

end Labels

end Directed
