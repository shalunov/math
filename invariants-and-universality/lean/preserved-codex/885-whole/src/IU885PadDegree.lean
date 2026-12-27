import IU885PadEntry
import IU885OneBit
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P n m a b c d i j x y r X Y Z U V : M}


theorem translate_oracle (t : Probes X Y) (u : Computes Y Z) : Computes X Z := by
  obtain ⟨p,h,q⟩ := u
  obtain ⟨P,l,o,a⟩ := emit h t (straight X)
  exact ⟨P,l,fun i b => a.answer (o i) Iff.rfl (q _ b)⟩

theorem padded_output (d : Interleave ∅ₘ Y X) (k : Computes Z Y) : Computes Z X := by
  obtain ⟨p,h,q⟩ := k
  obtain ⟨P,l,o,a⟩ := emit h (simple_probe Z) (unpad Z)
  refine ⟨P,l,fun i b => ?_⟩
  let x : Column.Index M := ⟨i,b⟩
  change AnswerBit P Z X x.val
  obtain ⟨c,y,w⟩ := Column.split x
  rw [w]
  cases c
  · exact .inr ⟨fun k => zero _ ((read_even d y).mp k),(o y).1⟩
  exact a.answer (o y).2 (read_odd d y) (q _ y.property)

theorem plain_output (d : Interleave ∅ₘ Y X) (k : Computes Z X) : Computes Z Y := by
  obtain ⟨p,h,q⟩ := k
  obtain ⟨P,l,o,a⟩ := emit h (simple_probe Z) (odd_load Z)
  refine ⟨P,l,fun i b => ?_⟩
  let x : Column.Index M := ⟨i,b⟩
  exact a.answer (o x) (read_odd d x).symm (q _ (push true x).property)

theorem padded_degree (v : Interleave ∅ₘ Y X) : DegreeOf Y d ↔ DegreeOf X d := by
  have t (Z : M) : (Computes Y Z ∧ Computes Z Y) ↔ (Computes X Z ∧ Computes Z X) :=
    ⟨fun a => ⟨translate_oracle (plain_probe v) a.1,padded_output v a.2⟩,
      fun a => ⟨translate_oracle (padded_probe v) a.1,plain_output v a.2⟩⟩
  exact ⟨fun h z => (h z).trans (and_congr_right fun _ => t z),
    fun h z => (h z).trans (and_congr_right fun _ => (t z).symm)⟩

theorem zero_computable (X : M) : Computes X ∅ₘ := by
  obtain ⟨_,_,r,u⟩ := Machine.code (M:=M) (num_lt (by decide : 0 < 5))
    zero_nat zero_nat zero_nat ∅ₘ ∅ₘ (num 1) (Ready.empty (num_nat 1)) (successor_mem _)
    (fun _ k => zero _ (edge_iff.mp k))
  obtain ⟨P,h,k⟩ := totalize r.1
  refine ⟨P,h,fun i a => .inr ⟨zero _,?_⟩⟩
  obtain ⟨s,v,t⟩ := initial_regs i a
  exact (At.start v t).finish (u _ k)
