import RR.ModelHorizon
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
namespace Shift

namespace Trial
variable {c : Coins m} {p q z : Op M}

def bitEvent (z : Op M) (x : Real M) (n w k : N M) (y : Real M) :=
  bit (trial z x n w y) k = 1

theorem bitEventR (z : Op M) (x : Real M) (n w k : N M) :
    Region M (bitEvent z x n w k) :=
  fun y => (bitD (trialD z (RV.const _) (Num.const _) (Num.const _) y) (Num.const _)).eq
    (Num.const _)

theorem bitEventL (sol : Solves c p q z) (x : Real M) (n w k : N M) :
    Local (depth c n) (bitEvent z x n w k) := by
  intro a b h
  unfold bitEvent
  rw [fixed_width c sol x n w a b h]
  exact id

def score (c : Coins m) (z : Op M) (x : Real M) (n w k : N M) :=
  size (bitEvent z x n w k) (depth c n)

theorem score_exact (sol : Solves c p q z) (x : Real M) (n w k : N M) :
    score c z x n w k =
      tally (fun j => Level (depth c n) j ∧ bitEvent z x n w k (sample j))
        (S (lastWord (depth c n))) := by
  let E := bitEvent z x n w k
  let l := depth c n
  have d : LocalPred M (fun j => Level l j ∧ E (sample j)) :=
    fun j => (levelD (Num.const _) j).and (bitEventR z x n w k (sampleD j))
  have h := tally_card (P:=fun j => Level l j ∧ E (sample j)) d (S (lastWord l))
  have e : (fun j => (Level l j ∧ E (sample j)) ∧ j < S (lastWord l)) = slice E l := by
    funext j
    apply propext
    constructor
    · exact fun t => ⟨_,(level_iff _ _).mp t.1.1,t.1.2⟩
    rintro ⟨y,rfl,u⟩
    have a : Level l (Cyl y l) := ⟨y,rfl⟩
    exact ⟨⟨a,bitEventL sol x n w k y _ (agreeCyl (sample_mem _)) u⟩,ltS.mpr (level_le _ _ a)⟩
  rw [e] at h
  exact h.value

theorem score_test (sol : Solves c p q z) {g : Fn M}
    (u : Computes (Null M) a) (v : Computes (Null M) b)
    (e : Computes (Null M) f) (t : Computes (Null M) g) :
    Test (fun i x => g i ≤ score c z x (a i) (b i) (f i)) := by
  let F := fun i j x => Level (depth c (a i)) j ∧ bitEvent z x (a i) (b i) (f i) (sample j)
  have s : Test (fun i => F (lo i) (hi i)) :=
    (test_check (levelPC (depthPC c (u.ap ident.left)) ident.right)).both
      (trial_test z (u.ap ident.left) (v.ap ident.left) ident.right (e.ap ident.left))
  apply (Test.vote (F:=F) s (lastWordPC (depthPC c u)).succ t).congr
  intro i x
  rw [score_exact sol]

end Trial

end Shift
end Lottery
end Listing
end RR.Internal
