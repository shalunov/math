import RR.ModelThreshold
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
variable {L K : N M → Real M} {t : N M}
def Inc (P : Real M → Prop) :=
  ∀ x y, (∀ k, bit x k = 1 → bit y k = 1) → P x → P y

theorem votes_one (l : RowsD L) (q : RowsD K)
    (h : ∀ j, j < n → j ≠ i → L j = K j) (k : N M) :
    votes L n k ≤ S (votes K n k) := by
  have x : Card (fun z => z = i) 1 := by
    apply Card.insert (x:=i) (P:=fun _ => False) (Card.zero fun _ => id) id
    intro j
    simp only [false_or]
  have a : LocalPred M (fun j => bit (L j) k = 1) :=
    fun j => (bitD (l j) (Num.const k)).eq (Num.const _)
  have b : LocalPred M (fun j => bit (K j) k = 1) :=
    fun j => (bitD (q j) (Num.const k)).eq (Num.const _)
  have r : plus (votes K n k) 1 = S (votes K n k) := by
    rw [show (1 : N M) = S 0 from rfl,ps,p0]
  rw [←r]
  apply union_count (tally_card a _) (tally_card b _) x
    (fun j => (b j).and (j.lt (Num.const _))) (fun j => j.eq (Num.const _))
  intro j d
  by_cases g : j = i
  · exact Or.inr g
  exact Or.inl ⟨by rw [← h _ d.2 g];exact d.1,d.2⟩

theorem interleave (l : RowsD L) (q : RowsD K)
    (h : ∀ j, j < n → j ≠ i → L j = K j) (v : j < s) (t : N M) (k : N M) :
    bit (threshold n t s L) k = 1 → bit (threshold n t j K) k = 1 := by
  rw [threshold_spec l,threshold_spec q]
  intro a
  exact ss.mp (tll (llt (Sle.mpr (strictR _ v)) a) (votes_one l q h k))

def Switch (F : N M → Real M → Real M) (i n : N M) :=
  ∀ x y j, j < n → j ≠ i → F j x = F j y

def Increasing (F : N M → Real M → Real M) :=
  ∀ i x y, (∀ k, bit x k = 1 → bit y k = 1) →
    ∀ k, bit (F i x) k = 1 → bit (F i y) k = 1

def Event (F : N M → Real M → Real M) (n t : N M) (P : Real M → Prop)
    (j : N M) (x : Real M) := P (threshold n t j (fun i => F i x))

variable {F : N M → Real M → Real M} {A' : Real M → Prop}

theorem rows (d : FamilyD M F) (x : Real M) : RowsD (fun i => F i x) :=
  fun i => d i (RV.const _)

theorem eventD (d : FamilyD M F) (p : Region M A') (n t : N M) :
    ChoiceDef M (Event F n t A') :=
  by
    intro Γ A J X j x
    exact p (thresholdD (B:=fun z i => F i (X z)) (Num.const _) (Num.const _) j
      (d (Num.norm (V.last _)) x.up))

theorem event_inc (d : FamilyD M F) (f : Increasing F) (a : Inc A') (n t j : N M) :
    Inc (Event F n t A' j) := by
  intro x y v
  apply a
  intro k
  rw [threshold_spec (rows d x),threshold_spec (rows d y)]
  exact fun r => tll r (tally_mono
    (fun i => (bitD (d i (RV.const x)) (Num.const _)).eq (Num.const _))
    (fun i => (bitD (d i (RV.const y)) (Num.const _)).eq (Num.const _))
    (fun i _ => f i x y v k))

theorem stair (d : FamilyD M F) (a : Inc A') (u : Switch F i n)
    (v : j < s) (t : N M) (x y : Real M) : Event F n t A' s x → Event F n t A' j y :=
  a _ _ (interleave (rows d x) (rows d y) (u x y) v t)

/-- A single possible exceptional threshold for the ENTIRE increasing
event, uniformly over all choices of the varying record. -/
theorem only_one (d : FamilyD M F) (a : Inc A') (u : Switch F i n)
    (t : N M) : ∃ b, ∀ j, j ≠ b → ∀ x y, Event F n t A' j x → Event F n t A' j y := by
  let Q := Event F n t A'
  by_cases h : ∃ b x y, Q b x ∧ ¬ Q b y
  · obtain ⟨b,x,y,r,v⟩ := h
    refine ⟨b,fun j e w z g => ?_⟩
    rcases total j b with (l|l)|l
    · exact (e l).elim
    · exact stair d a u l t x z r
    exact (v (stair d a u l t w y g)).elim
  exact ⟨0,fun j _ x y r => byContradiction (fun e => h ⟨j,x,y,r,e⟩)⟩

end Lottery

end Listing
end RR.Internal
