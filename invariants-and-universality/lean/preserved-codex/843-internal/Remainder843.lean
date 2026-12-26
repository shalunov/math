import Transfer843
open IU842 Classical
noncomputable section
namespace IU843FO
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
variable {V : Type u} [S : L.Structure V] {z w Y m n : V} {h : ZF z w}

theorem fee_pos (i : NN h) : 0 < i.fee :=
  lt_of_le_of_lt (Mass.nn _) (NN.feeLt i.nextGt)

/-- Exact subtraction of nonnegative cuts, by an internal supremum. -/
theorem split_mass (x y : Mass h) (hy : x ≤ y) : ∃ a : Mass h, x + a = y := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨D,hd⟩ := h.namedCuts
  obtain ⟨B,hb⟩ := h.sep D (fun t => ∃ r, plus z w x.val t r ∧ sub r y.val) (by fm)
  have ok (t : V) (ht : e t B) : cut z w t := (hd t).mp ((hb t).mp ht).1
  have law (a : Mass h) : e a.val B ↔ x + a ≤ y := by
    constructor
    · intro ha
      obtain ⟨r,u,v⟩ := ((hb _).mp ha).2
      rwa [h.plusUnique u (Mass.sum x a)] at v
    · exact fun le => (hb _).mpr ⟨(hd _).mpr a.ok,_,Mass.sum x a,le⟩
  obtain ⟨a,ua⟩ := h.supMass B y (by
    intro t ht
    let b : Mass h := ⟨t,ok _ ht⟩
    exact ⟨b.ok,le_trans (le_add_of_nonneg_left (Mass.nn x)) ((law b).mp ht)⟩)
  have ne : ∃ t, e t B := ⟨_,(law 0).mpr (by rwa [add_zero])⟩
  have bd : x + a ≤ y := by
    apply NN.squeeze
    intro i
    obtain ⟨b,bB,le⟩ := h.nearSup a ua ok ne (fee_pos i)
    rw [add_zero] at le
    exact (add_le_add le_rfl le).trans (by
      rw [← add_assoc]
      exact add_le_add ((law b).mp bB) le_rfl)
  refine ⟨a,le_antisymm bd ?_⟩
  by_contra no
  obtain ⟨p,pos,pay⟩ := Mass.gap (lt_of_not_ge no)
  rw [add_assoc] at pay
  have ab : a + Mass.real p ≤ a :=
    fun t ht => (ua t).mpr ⟨_,(law _).mpr pay,ht⟩
  have bad := (show a < a + Mass.real p from lt_add_of_pos_right _
    (by rw [← Mass.realZero]; exact Mass.realLt pos))
  exact bad.not_ge ab

def Difference (z w m n a t : V) :=
  cut z w t ∧ ∃ u v, G m a u ∧ G n a v ∧ plus z w u t v

theorem remainder_law (h : ZF z w) (lm : law z w (allY Y) m)
    (ln : law z w (allY Y) n) (le : leM m n) :
    ∃ r, law z w (allY Y) r ∧ ∀ a, sub a Y → mass h m a + mass h r a = mass h n a := by
  have : Nonempty V := ⟨z⟩
  let d (a : V) := if u : sub a Y then
      (split_mass _ _ ((h.massLe lm ln).mp le a u)).choose else (0 : Mass h)
  have spec (a) (u : sub a Y) : mass h m a + d a = mass h n a := by
    unfold d
    rw [dite_eq_left u]
    exact (split_mass _ _ ((h.massLe lm ln).mp le a u)).choose_spec
  obtain ⟨r,lr,er⟩ := h.existsLaw Y (Difference z w m n) (by unfold Difference; fm) d (by
    intro a ay t
    constructor
    · rintro ⟨ht,u,v,mu,nv,add⟩
      let c : Mass h := ⟨t,ht⟩
      rw [← h.valMass lm mu,← h.valMass ln nv] at add
      have e : mass h m a + c = mass h n a := Mass.ext (h.plusUnique (Mass.sum _ _) add)
      exact congrArg Mass.val (add_left_cancel (e.trans (spec a ay).symm))
    · rintro rfl
      exact ⟨(d a).ok,_,_,h.atMass lm ay,h.atMass ln ay,
        by rw [← spec a ay]; exact Mass.sum _ _⟩) (by
    have e := spec z (fun t ht => (h.empty t ht).elim)
    rwa [h.massZero lm,h.massZero ln,zero_add] at e) (by
    intro a b c ay by' cy dj un
    apply add_left_cancel (a:=mass h m c)
    rw [spec _ cy,← h.massSplit lm ay by' cy dj un,← h.massSplit ln ay by' cy dj un,
      ← spec a ay,← spec b by']
    ac_rfl) (by
    intro f a ff ua gr ay t bd
    apply le_of_add_le_add_left (a:=mass h m a)
    rw [spec _ ay]
    apply h.limitLe ln ff ua gr ay
    intro i b ib
    rw [← spec b (ff.typed ib).2]
    exact add_le_add (h.massMono lm
      (fun x xb => (ua x).mpr ⟨i,b,(ff.typed ib).1,ib,xb⟩) ay) (bd i b ib))
  exact ⟨r,lr,fun a ay => by rw [er _ ay,spec _ ay]⟩
end IU843FO
