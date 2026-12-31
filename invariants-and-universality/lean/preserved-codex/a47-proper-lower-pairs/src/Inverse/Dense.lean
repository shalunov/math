import Inverse.Category
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {F H : N M → Real M → Prop}
open Energy

def widespread (F : N M → Real M → Prop) :=
  ∀ i x n, ∃ y, Agree x y n ∧ F i y

theorem localBank (B : Real M) : OpenSeq (OpenAt B) := by
  rintro i x ⟨w,a,b⟩
  exact ⟨_,fun y e => ⟨w,a,b.transfer e⟩⟩

theorem widespreadBank (d : Dense B) : widespread (OpenAt B) := by
  intro i x n
  obtain ⟨y,h,k⟩ := d i (Cyl x n)
  exact ⟨y,agreeCyl h,k⟩

theorem fusion_near (d : ChoiceDef M F) (v : OpenSeq F) (r : widespread F) (X : Real M) (n : N M) :
    ∃ Y, Agree X Y n ∧ ∀ i, F i Y := by
  let G := fun i z => F i (patch n X z)
  have b : ChoiceDef M G := fun i z => d i (patchD (Num.const n) (RV.const X) z)
  have e : OpenSeq G := by
    intro i z h
    obtain ⟨k,u⟩ := v i _ h
    refine ⟨k,fun y a => u _ ?_⟩
    intro j l
    rw [patch_bit,patch_bit,a j l]
  obtain ⟨z,u⟩ := fusion b e
  refine ⟨patch n X z,fun i l => by rw [patch_bit,ite_eq_left l],fun i => ?_⟩
  rcases u i with a|⟨k,a⟩
  · exact a
  obtain ⟨y,h,w⟩ := r i (patch n X z) (plus k n)
  have l : Agree z (patch n z y) k := by
    intro j t
    rw [patch_bit]
    split
    · rfl
    rename_i m
    have p := h j (tll t (leP _ _))
    rwa [patch_bit,ite_eq_right m] at p
  have q : patch n X (patch n z y) = y := by
    apply Real.by_bit
    intro j
    rw [patch_bit,patch_bit]
    split
    · rename_i m
      have p := h j (tll m (leQ _ _))
      rwa [patch_bit,ite_eq_left m] at p
    rfl
  exact (a _ l (by unfold G; rwa [q])).elim

def mixOpen (F H : N M → Real M → Prop) (i : N M) (x : Real M) :=
  (lo i = 0 ∧ F (hi i) x) ∨ (lo i ≠ 0 ∧ H (hi i) x)

theorem mixD (a : ChoiceDef M F) (b : ChoiceDef M H) : ChoiceDef M (mixOpen F H) :=
  fun i x => ((i.lo.eq (Num.const 0)).and (a i.hi x)).or
    ((i.lo.eq (Num.const 0)).neg.and (b i.hi x))

theorem mixLocal (a : OpenSeq F) (b : OpenSeq H) : OpenSeq (mixOpen F H) := by
  rintro i x (⟨p,q⟩|⟨p,q⟩)
  · obtain ⟨k,c⟩ := a _ _ q
    exact ⟨k,fun y e => .inl ⟨p,c _ e⟩⟩
  obtain ⟨k,c⟩ := b _ _ q
  exact ⟨k,fun y e => .inr ⟨p,c _ e⟩⟩

theorem mixDense (a : widespread F) (b : widespread H) : widespread (mixOpen F H) := by
  intro i x n
  by_cases p : lo i = 0
  · obtain ⟨y,e,v⟩ := a (hi i) x n
    exact ⟨y,e,.inl ⟨p,v⟩⟩
  obtain ⟨y,e,v⟩ := b (hi i) x n
  exact ⟨y,e,.inr ⟨p,v⟩⟩

theorem mixZero (F H : N M → Real M → Prop) (i : N M) (x : Real M) :
    mixOpen F H (cp 0 i) x ↔ F i x := by simp [mixOpen]

theorem mixOne (F H : N M → Real M → Prop) (i : N M) (x : Real M) :
    mixOpen F H (cp 1 i) x ↔ H i x := by simp [mixOpen,nz]

end Inverse
