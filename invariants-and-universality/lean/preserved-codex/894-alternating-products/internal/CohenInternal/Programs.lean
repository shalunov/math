import CohenInternal.Boolean
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

open Representation (indexed compile_op)

def Exactly (p : Op M) (x : Real M) := ∃ v, run p x = graph v

theorem graph_criterion (U : Real M) : (∃ v, U = graph v) ↔
    ∀ i, bit U i = 1 ↔
    ((bit U (cp (lo i) 1) = 1 ∧ hi i = 1) ∨ (¬bit U (cp (lo i) 1) = 1 ∧ hi i = 0)) := by
  constructor
  · rintro ⟨V,rfl⟩ i
    rw [graph_spec,graph_pair]
    unfold bit
    split <;> simp [Ne.symm nz,eq_comm]
  intro h
  let f := fun i => bit U (cp i 1)
  have v : Inside f := ((Computes.self (bitIn U)).ap (ident.pair (kon 1))).1
  refine ⟨tape f,Real.by_mem fun i => ?_⟩
  rw [← bit_one,← bit_one,graph_spec,v.bit_tape,h]
  unfold f
  rw [bit_bool]
  unfold bit
  split <;> simp [Ne.symm nz,eq_comm]

theorem exact_three (p : Op M) : Three (Exactly p) := by
  have b := pos p (ident.left.pair (kon 1))
  have one := decidable_test (test_check (M:=M) (Check.eq ident.right (kon 1)))
  have zero := decidable_test (test_check (M:=M) (Check.eq ident.right (kon 0)))
  exact (universal ((pos p ident).iff ((b.both one).either (b.neg.both zero))).1).congr
    fun x => (graph_criterion (run p x)).symm

theorem indexed_live (M : Model.{u}) :
    Check (Null M) (fun i => (indexed (lo (lo i))).live (cp (hi (lo i)) (hi i))) := by
  simp only [indexed,lo_cp,hi_cp]
  have a := ident (o:=Null M) |>.left.right.pair ident.right.left
  have b := ident (o:=Null M) |>.right.right
  exact ((Finite.verifiedPC (blank M) b.right.left).both
    (Finite.rowPC b.right.left ident.left.left.left a (kon 0))).both
      ((Finite.verifiedPC (blank M) b.right.right).both
        (Finite.rowPC b.right.right ident.left.left.right a b.left))

theorem indexed_test (p : Op M) :
    Test (fun i x => bit (run (indexed (lo i)) (run p x)) (hi i) = 1) := by
  apply Test.congr (P:=fun i x => Hits (indexed (lo i)) (run p x) (hi i)) _
    (fun _ _ => (run_spec _ _ _).symm)
  apply Test.ex (F:=fun i t x => Fires (indexed (lo i)) (run p x) (hi i) t)
  apply (test_check (indexed_live M)).both
  simp only [indexed,hi_cp]
  exact test_dep p ident.right.right.left

theorem no_below_iff (H W : Real M) : (¬Listing.Below W H) ↔
    ∀ e, ∃ j, ¬(bit (run (indexed e) H) j = 1 ↔ bit W j = 1) := by
  constructor
  · intro n e
    exact not_forall.mp fun t => n ⟨indexed e,
      Real.by_mem fun i => bit_one.symm.trans ((t i).trans bit_one)⟩
  rintro h ⟨p,rfl⟩
  obtain ⟨e,v⟩ := compile_op p
  obtain ⟨j,b⟩ := h e
  exact b (by rw [v])

theorem no_below_three (p q : Op M) : Three (fun x => ¬Listing.Below (run q x) (run p x)) := by
  apply Three.congr _ (fun x => (no_below_iff _ _).symm)
  apply universal
  apply Two.ex (F:=fun e j x => ¬(bit (run (indexed e) (run p x)) j = 1 ↔ bit (run q x) j = 1))
  exact ((decidable_test (indexed_test p)).iff (pos q ident.right)).2

end CohenWords.Internal
