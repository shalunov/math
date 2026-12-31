import MartinLR.Transfer.SizeOracle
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

include u l p in
theorem tail_price (ad : AD M) (j : N M) :
    Thin (fun x => ∃ i, S j < i ∧ keep d' E i x) (S j) := by
  let P := fun i => keep d' E (plus (S j) (S i))
  have a : ChoiceDef M (keep d' E) := internal_event u (keepL l) (keepPC u l p)
  have b : ChoiceDef M P := fun i x => a ((Num.const _).add i.s) x
  apply (thin_sum (k:=S j) ad b (fun i => keep_price u l p _)).sub
  rintro r ⟨i,h,q⟩
  obtain ⟨n,w⟩ := apart (Sle.mpr h)
  refine ⟨n,?_⟩
  have z : plus (S j) (S n)=i := by rw [w]; simp only [plus_eq,succ_add];grind
  unfold P
  rwa [z]

theorem summable (ad : AD M) (u : Computes (IU823FO.bit Y) d')
    (l : ∀ i, Local (d' i) (E i))
    (p : Check (IU823FO.bit Y) (fun z => E (lo z) (sample (hi z))))
    (r : MartinLof Y T) :
    ∃ b, ∀ i, b<i → Thin (E i) i → ¬E i T := by
  obtain ⟨U,⟨f,h,e⟩,w⟩ := emit_decidable u (A:=keep d' E)
    (keepL l) (keepPC u l p) (P:=fun j i => S j < i) (Check.lt ident.left.succ ident.right)
  have q : IU8114.Budget U := by
    intro j n
    apply clopen_price (stageR _ _ _) (stageL _ _ _)
    apply (tail_price u l p ad j).sub
    exact fun x b => (w j x).mp (stage_open _ b)
  obtain ⟨j,v⟩ := r f U h e q
  refine ⟨S j,fun i hi d a => v ((w j T).mpr ⟨i,hi,?_,a⟩)⟩
  have m : Region M (E i) := fun x => internal_event u l p (Num.const _) x
  have z := clopen_price m (l i) d
  rwa [SignStream.scale] at z

end Test
end Visits
end MartinLR.Transfer
