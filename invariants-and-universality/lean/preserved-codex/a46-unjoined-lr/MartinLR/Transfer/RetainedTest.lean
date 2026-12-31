import MartinLR.Transfer.DrawCountCost
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m : N M}

open Engine

variable {q d z' : N M}

variable {β n w' : N M}

namespace Test
variable {E : N M → Real M → Prop} {d' : Fn M}
variable (u : Computes o d') (l : ∀ i, Local (d' i) (E i))
  (p : Check o (fun z => E (lo z) (sample (hi z))))
  (mono : ∀ i m n, m≤n → ∀ T, E (cp i m) T → E (cp i n) T)

def fitsBudget (d' : Fn M) (E : N M → Real M → Prop) (i : N M) :=
  IU821FO.size (E i) (d' i)*pow (lo i) ≤ pow (d' i)

def retain (d' : Fn M) (E : N M → Real M → Prop) (i : N M) (T : Real M) :=
  fitsBudget d' E i ∧ E i T

def collection (d' : Fn M) (E : N M → Real M → Prop) (i n : N M) (T : Real M) :=
  ∃ m, m≤n ∧ retain d' E (cp i m) T

def collected (d' : Fn M) (E : N M → Real M → Prop) (i : N M) (T : Real M) :=
  ∃ m, retain d' E (cp i m) T

include l in
theorem retainL (i : N M) : Local (d' i) (retain d' E i) :=
  fun _ _ b h => ⟨h.1,l _ _ _ b h.2⟩

include u l p

theorem fitsPC : Check o (fitsBudget d' E) :=
  Check.le (mulPC (cardPC u l p) (powerPC ident.left)) (powerPC u)

theorem retainPC : Check o (fun z => retain d' E (lo z) (sample (hi z))) :=
  ((fitsPC u l p).pre ident.left).both p

theorem retainD : ChoiceDef M (retain d' E) :=
  internal_event u (retainL l) (retainPC u l p)

theorem collectionD (i : N M) : ChoiceDef M (collection d' E i) := by
  intro Γ A I X n x
  let m := Num.norm (V.last A)
  exact IU823FO.D.exN ((m.le n.up).and (retainD u l p ((Num.const _).cp m) x.up))

theorem collectedD : ChoiceDef M (collected d' E) := by
  intro Γ A I X i x
  exact IU823FO.D.exN (retainD u l p (i.up.cp (Num.norm (V.last A))) x.up)

include mono

theorem collection_price (i n : N M) : Thin (collection d' E i n) i := by
  let A := fun m => m≤n ∧ fitsBudget d' E (cp i m)
  have d : LocalPred M A := fun m => (m.le (Num.const _)).and
    ((fitsPC u l p).localPred ((Num.const _).cp m))
  by_cases e : ∃ m, A m
  · obtain ⟨j,⟨_,a⟩,g⟩ := maximum (f:=fun x => x) d ⟨S n,fun _ h => ltS.mpr h.1⟩
      (graph_exists (Num.norm (V.root M))) e
    have r : Region M (E (cp i j)) := fun x => internal_event u l p (Num.const _) x
    apply (RR.Internal.Reading.clopen_thin (b:=i) r (l _) ?_).sub
    · rintro T ⟨m,b,w,y⟩
      exact mono i m j (g m ⟨b,w⟩) T y
    rw [SignStream.scale]
    rwa [fitsBudget,lo_cp] at a
  apply Shift.empty_price
  rintro T ⟨m,b,w,_⟩
  exact e ⟨m,b,w⟩

theorem collected_price (i : N M) : Thin (collected d' E i) i := by
  have z : nested (collection d' E i) := by
    rintro m n a T ⟨j,b,h⟩
    exact ⟨j,ll b a,h⟩
  have g (n) : Overt (collection d' E i n) := by
    rintro T ⟨j,b,h⟩
    exact ⟨_,fun U e => ⟨j,b,retainL l _ T U e h⟩⟩
  apply (union_price (collectionD u l p i) z g (collection_price u l p mono i)).sub
  rintro T ⟨m,h⟩
  exact ⟨m,m,refl _,h⟩

theorem collected_tail (ad : AD M) (j : N M) :
    Thin (fun T => ∃ z, S j<lo z ∧ retain d' E z T) (S j) := by
  let P := fun i => collected d' E (plus (S j) (S i))
  have a : ChoiceDef M P := fun i x => collectedD u l p ((Num.const _).add i.s) x
  apply (thin_sum (k:=S j) ad a (fun _ => collected_price u l p mono _)).sub
  rintro T ⟨z,h,w⟩
  obtain ⟨n,b⟩ := apart (Sle.mpr h)
  refine ⟨n,hi z,?_⟩
  have t : plus (S j) (S n)=lo z := by rw [b];simp only [plus_eq,succ_add];grind
  rwa [t,full_pair]

end Test
end Visits
end MartinLR.Transfer
