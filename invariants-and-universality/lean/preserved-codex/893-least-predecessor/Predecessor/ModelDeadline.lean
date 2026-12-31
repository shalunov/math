import Predecessor.ModelSamples

/-! Passage from pointwise termination to a common internal bound.
The slack in NearFull absorbs arbitrarily small exceptional open sets,
so successive bounds may be chosen at the same sample cylinder. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}

open FirstJump.Internal.Shifted (seven hundred_bound)

theorem slack_add {r c : N M} (p : t ≤ plus a r)
    (h : plus (stretch (times c a) k) b ≤ stretch b k)
    (q : stretch (times c r) (S k) ≤ b) :
    plus (stretch (times c t) (S k)) b ≤ stretch b (S k) := by
  apply ll (monoL _ (stretch_mono _ (left_mono _ p)))
  rw [times_add,stretch_add,stretch_s (times c a),stretch_s b]
  have v := sum_mono h h
  rw [add_swap] at v
  rw [add_assoc]
  exact ll (monoR _ (sum_mono q (refl _))) v

def marginDepth (w k : N M) := plus (plus (seven M) (S k)) (lo w)

theorem margin_price (l : lo w ≤ n) (h : stretch a (marginDepth w k) ≤ pow n) :
    stretch (times (hundred M) a) (S k) ≤ amt universeSet (sample w) (lo w) n := by
  have q : hundred M ≤ pow (seven M) := ll (leP _ _) (hundred_bound M)
  have p : times (hundred M) a ≤ stretch a (seven M) := by
    rw [←power_left,times_comm, times_comm (pow _)]
    exact left_mono _ q
  apply ll (stretch_mono _ p)
  apply cancel_stretch (n:=lo w)
  rw [cylinder_mass _ l,←stretch_assoc,←stretch_assoc,←add_assoc]
  exact h

theorem absorb {U : Real M}
    (u : ∀ x, Agree (sample w) x (lo w) → ¬ OpenAt U 0 x → P x)
    (b : ∀ n, lo w ≤ n →
      plus (stretch (times (hundred M) (amt (stage U 0 n) (sample w) (lo w) n)) k)
        (amt universeSet (sample w) (lo w) n) ≤
        stretch (amt universeSet (sample w) (lo w) n) k)
    (t : Thin (fun x => P x ∧ ¬T x) (marginDepth w k)) : NearFull T w := by
  let j := marginDepth w k
  obtain ⟨B,v,z⟩ := t
  let p := Num.norm (V.root M)
  obtain ⟨E,h⟩ := mark_set (fun _ i => Mark U 0 i ∨ Mark B j i)
    ((markD (RV.const _) (Num.const _) p.hi).or (markD (RV.const _) (Num.const _) p.hi))
  refine ⟨E,S k,?_,?_⟩
  · intro x a r
    have q := u x a (by
      rintro ⟨i,m,c⟩
      exact r ⟨i,(h _ _).mpr (.inl m),c⟩)
    apply byContradiction
    intro y
    obtain ⟨i,m,c⟩ := z x ⟨q,y⟩
    exact r ⟨i,(h _ _).mpr (.inr m),c⟩
  intro n l
  apply slack_add _ (b n l) (margin_price l ((bound_iff _ _).mp v n))
  have d := @blockR M _ (stageR E 0 n) (sample w) (lo w)
  have g := @blockR M _ (stageR U 0 n) (sample w) (lo w)
  apply union_count (size_card d _) (size_card g _) (size_card (stageR B j n) _)
    (slice_local g _) (slice_local (stageR B j n) _)
  rintro _ ⟨x,rfl,a,i,m,s,c⟩
  exact ((h _ _).mp s).imp
    (fun q => ⟨x,rfl,a,i,m,q,c⟩) (fun q => ⟨x,rfl,i,m,q,c⟩)

theorem uniform_stage (ad : AD M) {F : N M → Real M → Prop}
    (d : Region M P) (p : NearFull P w) (f : ChoiceDef M F) (u : nested F)
    (e : ∀ x, P x → ∃ i, F i x) : ∃ i, NearFull (fun x => P x ∧ F i x) w := by
  obtain ⟨U,k,h,g⟩ := p
  let J := fun i x => P x → F i x
  have q : ChoiceDef M J := fun i x => (d x).imp (f i x)
  have m : nested J := fun l x r y => u l x (r y)
  have s (x) : ∃ i, J i x := by
    by_cases a : P x
    · obtain ⟨i,t⟩ := e x a
      exact ⟨i,fun _ => t⟩
    exact ⟨0,fun r => (a r).elim⟩
  obtain ⟨i,l⟩ := eventual_all ad q m s (marginDepth w k)
  exact ⟨i,absorb h g (l.sub fun _ b r => b.2 ⟨b.1,r b.1⟩)⟩

end LeastPred.Internal
