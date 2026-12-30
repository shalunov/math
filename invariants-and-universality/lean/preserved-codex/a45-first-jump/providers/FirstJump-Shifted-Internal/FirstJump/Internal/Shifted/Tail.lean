import FirstJump.Internal.Shifted.Endpoint
import FirstJump.Majorants.Internal
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open Listing
open FirstJump.Majorants.Internal (baseWord tests pairWord seedWord Event Live Hit)

def conditioned (c : N M) (s : Real M) := tape (fun i =>
  if i < lo c then bit (sample c) i else bit s (cut i (lo c)))

theorem conditionedD (c : Num A i) (v : RV A x) :
    RV A (fun z => conditioned (i z) (x z)) := by
  apply FnV.tape
  let j := Num.norm (V.last A)
  exact Num.cond (j.lt c.lo.up) (bitD (sampleD c).up j) (bitD v.up (j.cut c.lo.up))

theorem conditioned_bit (c : N M) (s : Real M) (i : N M) :
    bit (conditioned c s) i = if i < lo c then bit (sample c) i else bit s (cut i (lo c)) := by
  let j := Num.norm (V.root M)
  have u : Inside (fun i => if i < lo c then bit (sample c) i else bit s (cut i (lo c))) :=
    graph_exists (Num.cond (j.lt (Num.const _)) (bitD (RV.const _) j)
      (bitD (RV.const _) (j.cut (Num.const _))))
  rw [conditioned,u.bit_tape]
  split <;> exact bit_bool _ _

theorem conditioned_prefix (c : N M) (s : Real M) :
    Agree (sample c) (conditioned c s) (lo c) := by
  intro i h
  rw [conditioned_bit,ite_eq_left h]

theorem conditioned_tail (c : N M) (s : Real M) :
    Exit.tail (conditioned c s) (lo c) = s := by
  apply Real.by_bit
  intro j
  rw [Exit.tail_bit,conditioned_bit,ite_eq_right (nlt (leP _ _)),Exit.cut_plus]

theorem conditioned_inverse {c : N M} (h : Agree (sample c) s (lo c)) :
    conditioned c (Exit.tail s (lo c)) = s := by
  apply Real.by_bit
  intro j
  rw [conditioned_bit]
  split
  · exact h _ ‹_›
  obtain ⟨z,rfl⟩ := apart ((total (lo c) j).resolve_right ‹_›)
  rw [Exit.cut_plus,Exit.tail_bit]

theorem conditioned_agree (c : N M) (p : Agree s t n) :
    Agree (conditioned c s) (conditioned c t) n := by
  intro j l
  rw [conditioned_bit,conditioned_bit]
  split
  · rfl
  obtain ⟨z,rfl⟩ := apart ((total (lo c) j).resolve_right ‹_›)
  rw [Exit.cut_plus]
  exact p _ (llt (leQ _ _) l)

theorem tests_for (B : Real M) (n : N M) :
    ∃ w, Shows w B ∧ ∀ T, Shows w T → Refines n B T := by
  by_cases p : ∃ i, bit B i = 1
  · obtain ⟨a,z⟩ := p
    let f := fun i => if bit B i = 1 then i else a
    let j := Num.norm (V.root M)
    have u : Inside f := graph_exists
      (Num.cond ((bitD (RV.const B) j).eq (Num.const _)) j (Num.const _))
    refine ⟨tab n f,?_,?_⟩
    · intro i l
      rw [lo_tab] at l
      rw [look_tab u l]
      unfold f
      split
      · assumption
      exact z
    intro T v i l y
    have e := v i (by rw [lo_tab];exact l)
    rwa [look_tab u l,show f i = i from ite_eq_left y] at e
  exact ⟨tab 0 (fun _ => 0),fun i l => (lt0 _ (by rw [lo_tab] at l;exact l)).elim,
    fun _ _ i _ e => (p ⟨i,e⟩).elim⟩

/-- Row d stores the two program indices and the conditioned cylinder.
The price coordinate ranges over all internal n, including a spare row at 0. -/
def chartRow (d n : N M) := cp (cp (hi (lo d)) (hi d)) n
def lev (h : N M) := hi h
def successful (b B m u : Real M) (h : N M) (s : Real M) :=
  Raw b B m u (lo (lo h)) (pred (hi h)) (conditioned (hi (lo h)) s)

theorem lev_in (M : Model.{u}) : Inside (lev (M:=M)) :=
  graph_exists (Num.norm (V.root M)).hi

theorem chartRow_in (d : N M) : Inside (chartRow d) :=
  graph_exists ((Num.const _).cp (Num.norm (V.root M)))

theorem lev_chartRow (d n : N M) : lev (chartRow d n) = n := hi_cp _ _

theorem successful_row (b B m u : Real M) (d n : N M) (s : Real M) :
    successful b B m u (chartRow d (S n)) s ↔
      Raw b B m u (hi (lo d)) n (conditioned (hi d) s) := by
  simp only [successful,chartRow,lo_cp,hi_cp,pred_s]

end FirstJump.Internal.Shifted
