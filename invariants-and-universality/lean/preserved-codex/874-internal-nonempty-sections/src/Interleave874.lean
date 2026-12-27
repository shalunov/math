import Mass874
import IU862FairUnique
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

def slot (k n i : N B) := plus (times k n) i

theorem le_block (h : 0 < k) (e : n ≤ m) : times k n ≤ times k m := by
  rcases e with rfl|a
  · exact refl _
  · exact le_of_lt (mul_strict_of_pos_left h a)

theorem slot_cut (h : 0 < k) (b : i < k) :
    slot k n i < times k m ↔ n < m := by
  constructor
  · intro e
    exact (split_lt n m).resolve_right (fun a => nlt (ll (le_block h a) (leP _ _)) e)
  · intro l
    apply tll _ (le_block h (Sle.mpr l))
    rw [mul_succ]
    exact strictR _ b

theorem slot_inj (h : 0 < k) (a : i < k) (b : j < k)
    (e : slot k n i = slot k m j) : n = m ∧ i = j := by
  have r : n = m := by
    apply anti
    · exact (total n m).resolve_right (fun l =>
        nlt (leP _ _) (e.symm ▸ (slot_cut h b).mpr l : slot k n i < times k n))
    · exact (total m n).resolve_right (fun l =>
        nlt (leP _ _) (e ▸ (slot_cut h a).mpr l : slot k m j < times k m))
  subst m
  exact ⟨rfl,IU823FO.cancel e⟩

theorem slots (h : 0 < k) (t : N B) : ∃ n i, i < k ∧ t = slot k n i := by
  refine D.ind (r:=fun t => ∃ n i, i < k ∧ t = slot k n i) ?_ ⟨0,0,h,by simp [slot]⟩ ?_ t
  · apply D.exN
    apply D.exN
    exact ((Num.norm (V.last _)).lt (Num.const _)).and
      ((Num.norm (V.root _)).up.up.eq
        ((numTimes (Num.const _) (Num.norm (V.last _).up)).add (Num.norm (V.last _))))
  · rintro t ⟨n,i,a,rfl⟩
    rcases Sle.mpr a with u|v
    · exact ⟨S n,0,h,by rw [slot,slot,mul_succ,p0,← u,ps]⟩
    · exact ⟨n,S i,v,by rw [slot,slot,ps]⟩

theorem wide (h : 0 < k) (n : N B) : n ≤ times k n := by
  obtain ⟨a,hk⟩ := (casesN k).resolve_left (ne_of_lt h).symm
  rw [hk,succ_mul]
  exact leQ _ _

#print axioms slot_cut
#print axioms slot_inj
#print axioms slots
#print axioms wide
end IU874.Link
