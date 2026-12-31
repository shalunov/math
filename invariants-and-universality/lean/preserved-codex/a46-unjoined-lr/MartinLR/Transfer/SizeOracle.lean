import MartinLR.Transfer.DrawOracle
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
theorem internal_event : ChoiceDef M E := by
  intro Γ A I X i x
  let w := cylD x ((FnV.fixed u.1).call i)
  apply (p.localPred (i.cp w)).congr
  intro z
  rw [lo_cp,hi_cp]
  have a := agreeCyl (sample_mem (Cyl (X z) (d' (I z))))
  exact ⟨l _ _ _ (fun k h => (a k h).symm),l _ _ _ a⟩

include u l p in
theorem cardPC : Computes o (fun i => IU821FO.size (E i) (d' i)) := by
  let P := fun i j => E i (Energy.point (cube o (d' i)) j)
  have q : Check o (fun z => P (lo z) (hi z)) := by
    apply (p.pre (ident.left.pair ((((Alphabet.all o).choose_spec.1.ap u).ap ident.left).look
      ident.right))).congr
    intro z
    rw [lo_cp,hi_cp]
    rfl
  have v := MartinLR.Weighted.sigmaPC (F:=fun i j => Grid.bit (P i j)) (powerPC u) (bitPC q)
  apply v.cong
  intro i
  have a : Region M (E i) := fun x => internal_event u l p (Num.const _) x
  exact ind_mass (cube o (d' i)) a (l _)

def Affordable (d : Fn M) (E : N M → Real M → Prop) (i : N M) :=
  IU821FO.size (E i) (d i) * pow i ≤ pow (d i)

def keep (d : Fn M) (E : N M → Real M → Prop) (i : N M) (x : Real M) :=
  Affordable d E i ∧ E i x

include u l p in
theorem affordPC : Check o (Affordable d' E) :=
  Check.le (mulPC (cardPC u l p) (powerPC ident)) (powerPC u)

include u l p in
theorem keepPC : Check o (fun z => keep d' E (lo z) (sample (hi z))) :=
  ((affordPC u l p).pre ident.left).both p

include u l p in
theorem keep_price (i : N M) : Thin (keep d' E i) i := by
  by_cases h : Affordable d' E i
  · have e : Region M (E i) := fun x => internal_event u l p (Num.const _) x
    apply (Reading.clopen_thin (b:=i) e (l i) ?_).sub (fun _ b => b.2)
    rw [SignStream.scale]
    exact h
  exact empty_price (fun _ a => h a.1) _

include l in
theorem keepL (i : N M) : Local (d' i) (keep d' E i) := fun _ _ a b => ⟨b.1,l i _ _ a b.2⟩

end Test
end Visits
end MartinLR.Transfer
