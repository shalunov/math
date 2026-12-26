import IU1636Iteration

/-! Restriction to the initial forcing. The section of an old open
on a pair is its section on the base, with arbitrary joins preserved. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

def pull (F : Table P) (e : Roster) (b : B) : PosetRO (Pair F e) :=
  event fun p : Pair F e => condition p.base ≤ b

theorem pull_iff (p : Pair F e) (b : B) :
    condition p ≤ pull F e b ↔ condition p.base ≤ b := by
  refine ⟨fun h => ?_,fun h => event_intro h⟩
  apply (condition_le_iff _ _).mpr
  apply (regularize_roSet _ _).mp
  intro q hq
  have hm : p.move hq ≤ p := ⟨hq,le_rfl⟩
  obtain ⟨r,hr,t,ht,hrt⟩ := event_refine ((condition_mono hm).trans h)
  exact ⟨r.base,Pair.fst hr,(condition_le_iff _ _).mp ((condition_mono (Pair.fst hrt)).trans ht)⟩

theorem by_principal {Q : Type} [Preorder Q] {b c : PosetRO Q}
    (h : ∀ p : Q, condition p ≤ b → condition p ≤ c) : b ≤ c :=
  fun p hp => (condition_le_iff _ _).mp (h p ((condition_le_iff _ _).mpr hp))

theorem pull_order {b c : B} : pull F e b ≤ pull F e c ↔ b ≤ c := by
  constructor
  · intro h
    exact by_principal fun p hp =>
      (pull_iff (Pair.empty F e p) c).mp (((pull_iff (Pair.empty F e p) b).mpr hp).trans h)
  · exact fun h => by_principal fun p hp => (pull_iff _ _).mpr (((pull_iff _ _).mp hp).trans h)

theorem pull_inf (F : Table P) (e : Roster) (b c : B) :
    pull F e (b ⊓ c) = pull F e b ⊓ pull F e c := by
  apply le_antisymm (le_inf (pull_order.mpr inf_le_left) (pull_order.mpr inf_le_right))
  refine by_principal fun p hp => (pull_iff _ _).mpr ?_
  exact le_inf ((pull_iff _ _).mp (hp.trans inf_le_left))
    ((pull_iff _ _).mp (hp.trans inf_le_right))

theorem pull_iInf {I : Type} (F : Table P) (e : Roster) (f : I → B) :
    pull F e (⨅ i, f i) = ⨅ i, pull F e (f i) := by
  refine le_antisymm (le_iInf fun i => pull_order.mpr (iInf_le _ i)) ?_
  exact by_principal fun p hp => (pull_iff _ _).mpr
    (le_iInf fun i => (pull_iff _ _).mp (hp.trans (iInf_le _ i)))

theorem pull_iSup {I : Type} (F : Table P) (e : Roster) (f : I → B) :
    pull F e (⨆ i, f i) = ⨆ i, pull F e (f i) := by
  refine le_antisymm (dense_le fun p hp => ?_) (iSup_le fun i => pull_order.mpr (le_iSup _ i))
  obtain ⟨q,hq,i,hi⟩ := condition_choose ((pull_iff _ _).mp hp)
  exact ⟨p.move hq,⟨hq,le_rfl⟩,le_iSup_of_le i ((pull_iff _ _).mpr hi)⟩

theorem pull_top (F : Table P) (e : Roster) : pull F e ⊤ = ⊤ :=
  top_unique (by_principal fun _ _ => (pull_iff _ _).mpr le_top)
theorem pull_bot (F : Table P) (e : Roster) : pull F e ⊥ = ⊥ :=
  bot_unique (by_principal fun p hp => (positive p.base (bot_unique ((pull_iff _ _).mp hp))).elim)

def raised {X : Type} (F : Table P) (e : Roster) (i : Index B X) : Index (PosetRO (Pair F e)) X where
  piece a := pull F e (i.piece a)
  total := by rw [← pull_iSup,i.total,pull_top]
  apart := by
    intro a b h
    apply disjoint_iff.mpr
    rw [← pull_inf, disjoint_iff.mp (i.apart h),pull_bot]

def mix {X : Type} (i : Index B X) (v : X → D) : D :=
  ⨆ a, pull F e (i.piece a) ⊓ v a

theorem mix_at {X : Type} (i : Index B X) (v : X → D) (a : X) {p : D}
    (h : p ≤ pull F e (i.piece a)) : p ⊓ mix i v = p ⊓ v a := by
  refine le_antisymm ?_ (le_inf inf_le_left (le_iSup_of_le a (inf_le_inf_right _ h)))
  rw [mix,inf_iSup_eq]
  refine iSup_le fun b => ?_
  by_cases he : a = b
  · subst b
    exact inf_le_inf_left p inf_le_right
  exact ((le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_left)).trans
    (disjoint_iff_inf_le.mp ((raised F e i).apart he))).trans bot_le
end IU.Model1636.Steps
