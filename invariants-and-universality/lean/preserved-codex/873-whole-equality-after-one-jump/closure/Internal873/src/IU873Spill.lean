import IU873Light
/-! On a part where the padded image has bounded likelihood, the
preimage of the first large spill is charged against the tail of the
open complement of the chart. No conditional probability is assumed. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

variable {j k : Γ → N M} {y : Γ → Real M}
open IU873.Machine (matchesAt matchesD matchesL matches_mono matches_union preimage Found foundD padded paddedD totalCount spillCount Spill spillR Passed Leak Crosses)

open IU873.Machine (Recovers PieceDomain inverse_window)
variable {B W s r C : Real M} {G : M.obj} {p q J w n m : N M}

def outside (B W : Real M) (p J : N M) : Cells M :=
  fun w m a => raw B p w m a ∧ Tail W 0 J m a

theorem outsideD (B W : Real M) (p J : N M) : CellsD (outside B W p J) :=
  fun w m a => (rawD B p w m a).and
    ((stageD (RV.const W) (Num.const _) m a).and ((stageR W 0 J) a).neg)

theorem outsideS (B W : Real M) (p J : N M) : Separate (outside B W p J) :=
  fun _ _ _ _ t u => readersS B p (fun _ => cp 0 0) _ _ _ _ t.1 u.1

theorem outsideL (B W : Real M) (p J w m : N M) : Local m (outside B W p J w m) := by
  intro a b h t
  rcases total J m with l|l
  · exact ⟨readersL _ _ _ _ _ a b h t.1,tailL W 0 l a b h t.2⟩
  exact (t.2.2 (stage_mono (.inr l) _ t.2.1)).elim

theorem outside_mono (B W : Real M) (p J w : N M) (l : m ≤ n) (a) :
    outside B W p J w m a → outside B W p J w n a :=
  fun t => ⟨readers_mono _ _ _ _ l a t.1,stage_mono l a t.2.1,t.2.2⟩

def Surge (B W : Real M) (p J j K w : N M) :=
  (∀ m, stretch (size (raw B p w m) m) (lo w) ≤ stretch (pow m) K) ∧
  ∃ m, Excess (outside B W p J) 0 (S j) w m

theorem surgeD (B W : Real M) (p J j K : N M) : LocalPred M (Surge B W p J j K) := by
  intro Δ A i t
  let m := Num.norm (V.last A)
  apply D.and
  · apply D.allN
    exact (stretchD (freqD (rawD _ _) t.up m) t.up.lo).le
      (stretchD (stretchD (Num.const _) m) (Num.const _))
  apply D.exN
  exact excessD (outsideD B W p J) (Num.const _) (Num.const _) t.up m

def surgeGate (B W : Real M) (p J j : N M) := Excess (outside B W p J) 0 (S j)
def flooded (B W : Real M) (p J j K : N M) :=
  Swept (selectCells (Surge B W p J j K) (surgeGate B W p J j) (raw B p))
def reserve (j K : N M) := plus (S j) (plus K j)

theorem surge_charge {a b k j v : N M}
    (u : stretch a v ≤ stretch (pow m) k)
    (h : pow m < stretch b (plus v (S j))) :
    stretch a j ≤ stretch b (reserve j k) := by
  apply cancel_stretch (n:=v)
  rw [stretch_swap a,stretch_swap b,reserve,stretch_assoc,stretch_assoc]
  have z := stretch_mono k (.inr h)
  rw [stretch_assoc] at z
  exact stretch_mono _ (ll u z)

theorem flooded_thin {j K : N M} (t : NearStage W 0 (reserve j K) J) (B : Real M)
    (p : N M) : Thin (flooded B W p J j K) j := by
  have d : LocalPred M (Surge B W p J j K) := surgeD _ _ _ _ _ _
  have e : GateD (surgeGate B W p J j) :=
    fun w m => excessD (outsideD _ _ _ _) (Num.const _) (Num.const _) w m
  have a : ∀ w {m n}, m ≤ n → surgeGate B W p J j w m → surgeGate B W p J j w n :=
    fun _ {_ _} l => excess_mono (outsideD B W p J) (outsideL _ _ _ _)
      (fun w {_ _} => outside_mono _ _ _ _ w) l
  apply selected_budget d e (rawD _ _) (fun _ _ _ => readersL _ _ _ _ _)
    (readersS _ _ _) (outsideD B W p J) (fun _ _ _ => outsideL _ _ _ _ _ _)
    (outsideS _ _ _ _) j (reserve j K) a
    (fun w {_ _} l => readers_mono _ _ _ w l)
  · rintro w m ⟨v,_,u⟩
    unfold surgeGate Excess at u
    rw [stretch_zero] at u
    exact surge_charge (v.2.1.1 m) u
  intro m
  rcases total J m with l|l
  · have b := select_coherent d e (outsideD B W p J) (fun _ _ _ => outsideL _ _ _ _ _ _)
      (outsideS _ _ _ _)
    apply ll _ (near_tail t l)
    exact stretch_mono _ (size_mono (batchR b.1 _ _) (tailR _ _ _ _) _
      fun _ ⟨_,_,v⟩ => v.2.2)
  rw [blank _ (fun _ ⟨_,_,v⟩ => v.2.2.2 (stage_mono (.inr l) _ v.2.2.1)),zero_stretch]
  exact zle _

end IU873
