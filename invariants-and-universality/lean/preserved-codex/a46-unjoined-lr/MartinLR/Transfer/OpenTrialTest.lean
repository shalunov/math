import MartinLR.Transfer.RetainedTest
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 90000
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

include mono in
theorem open_summable (ad : AD M) (u : Computes (IU823FO.bit Y) d')
    (l : ∀ i, Local (d' i) (E i))
    (p : Check (IU823FO.bit Y) (fun z => E (lo z) (sample (hi z))))
    (r : MartinLof Y T) :
    ∃ b, ∀ i, b<i → ∀ m, Thin (E (cp i m)) i → ¬E (cp i m) T := by
  obtain ⟨U,⟨f,h,e⟩,w⟩ := emit_decidable u (A:=retain d' E)
    (retainL l) (retainPC u l p) (P:=fun j z => S j<lo z)
    (Check.lt ident.left.succ ident.right.left)
  have q : IU8114.Budget U := by
    intro j n
    apply clopen_price (stageR _ _ _) (stageL _ _ _)
    apply (collected_tail u l p mono ad j).sub
    exact fun x b => (w j x).mp (stage_open _ b)
  obtain ⟨j,v⟩ := r f U h e q
  refine ⟨S j,fun i hi m d a => v ((w j T).mpr ⟨cp i m,by rwa [lo_cp],?_,a⟩)⟩
  have b : Region M (E (cp i m)) := fun x => internal_event u l p (Num.const _) x
  have z := clopen_price b (l _) d
  rw [fitsBudget,lo_cp]
  rwa [SignStream.scale] at z

end Test

namespace Book
def reportX (q : N M) := lo (hi (hi (config J q)))
def reportT (q : N M) := hi (hi (hi (config J q)))

def exceptions (sign : Fn M) (z : N M) :=
  Failed J O (lo (point J (lo z))) (nodeID J (lo z)) (reportX J (lo z)) (reportT J (lo z))
    (sign (lo z)) (hi z)
def useExceptions (z : N M) :=
  useAll J O (lo (point J (lo z))) (nodeID J (lo z)) (lo (reportX J (lo z))) (hi z)

theorem exceptions_eq (v : AtCall J k c x t) (sign : Fn M) (m : N M) :
    exceptions J O sign (cp (lo x) m)=Failed J O k c x t (sign (lo x)) m := by
  obtain ⟨j,r⟩ := v.1
  have h : entry J k j=visit c x t := r
  simp only [exceptions,reportX,reportT,lo_cp,hi_cp,nodeID,selected_at J (asVisit J r),
    config_at J (asVisit J r),h,visit]

theorem trial_tail (ad : AD M) (key : TLe C.K Y) (y : C.o=IU823FO.bit Y)
    (rand : MartinLof Y T) (sign : Computes C.o f) :
    ∃ b, ∀ i, b<i → ∀ m, Thin (exceptions J O f (cp i m)) i →
      ¬exceptions J O f (cp i m) T := by
  have h : Computes C.o (IU823FO.bit C.K) := y.symm ▸ (show Computes (IU823FO.bit Y) _ from key)
  let a := ((configPC J).ap (ident.left (o:=C.o))).right.right
  let c := ((configPC J).ap (ident.left.left (o:=C.o))).right.right
  have g : Computes C.o (useExceptions J O) :=
    useAllPC J O y ((pointPC J).ap ident.left).left ((nodePC J).ap ident.left) a.left.left ident.right
  have p : Check C.o (fun z => exceptions J O f (lo z) (sample (hi z))) :=
    failedPC J O y h ((pointPC J).ap ident.left.left).left ((nodePC J).ap ident.left.left)
      c.left c.right (sign.ap ident.left.left) ident.left.right ident.right
  rw [y] at g p
  have l : ∀ i, Local (useExceptions J O i) (exceptions J O f i) :=
    fun i => failedL J O y h (lo (point J (lo i))) (nodeID J (lo i)) (reportX J (lo i)) (reportT J (lo i)) (f (lo i)) (hi i)
  apply Test.open_summable (E:=exceptions J O f) _ ad g l p rand
  intro i m n r T
  simp only [exceptions,lo_cp,hi_cp]
  exact failedMono J O y h _ _ _ _ _ r T

end Book
end Visits
end MartinLR.Transfer
