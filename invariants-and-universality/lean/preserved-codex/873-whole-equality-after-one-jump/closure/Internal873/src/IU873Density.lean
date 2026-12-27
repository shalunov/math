import IU873Receiver
/-! A density cylinder for an internal closed set. The error budget j
is arbitrary in the model. -/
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

def clip (W : Real M) (n : N M) : Cells M :=
  fun w m a => InCyl a w ∧ Tail W 0 n m a

theorem clipD (W : Real M) (n : N M) : CellsD (clip W n) :=
  fun w m a => (inCylD a w).and
    ((stageD (RV.const _) (Num.const _) m a).and ((stageR W 0 n) a).neg)


def part (W : Real M) (n : N M) : Cells M :=
  fun w m a => lo w ≤ m ∧ clip W n w m a

theorem partD (W : Real M) (n : N M) : CellsD (part W n) :=
  fun w m a => (w.lo.le m).and (clipD W n w m a)

theorem partL (W : Real M) (n w m : N M) : Local m (part W n w m) := by
  intro a b h t
  rcases total n m with l|l
  · exact ⟨t.1,t.2.1.transfer (h.mono t.1),tailL W 0 l a b h t.2.2⟩
  exact (t.2.2.2 (stage_mono (.inr l) _ t.2.2.1)).elim

theorem partS (W : Real M) (n : N M) : Separate (part W n) :=
  fun _ _ m _ t u => windowsS M _ _ m _ t.2.1 u.2.1

theorem part_mono (W : Real M) (n w : N M) {i j : N M} (l : i ≤ j) (a) :
    part W n w i a → part W n w j a :=
  fun t => ⟨ll t.1 l,t.2.1,stage_mono l a t.2.2.1,t.2.2.2⟩

def DenseWord (W : Real M) (j n w : N M) :=
  ∀ m, stretch (size (part W n w m) m) (plus (lo w) j) ≤ pow m

theorem dense_cylinder {k : N M} (u : Large W k) (j : N M) :
    ∃ n a, ¬ OpenAt W 0 a ∧ DenseWord W j n (Cyl a n) := by
  obtain ⟨n,t⟩ := near_stage W 0 (plus j k)
  let F := part W n
  let P := fun w => lo w = n
  let Q := Excess F 0 j
  have d : LocalPred M P := fun w => w.lo.eq (Num.const _)
  have e : GateD Q := fun w m => excessD (partD W n) (Num.const _) (Num.const _) w m
  have g : Coherent (selectCells P Q F) :=
    select_coherent d e (partD W n) (fun _ _ _ => partL _ _ _ _) (partS W n)
  have b : ∀ m, stretch (size (batch (selectCells P Q F) m m) m) (plus j k) ≤ pow m := by
    intro m
    rcases total n m with l|l
    · apply ll _ (near_tail t l)
      exact stretch_mono _ (size_mono (batchR g.1 _ _) (tailR _ _ _ _) _
        fun _ ⟨_,_,v⟩ => v.2.2.2)
    rw [blank _ (fun _ ⟨_,_,v⟩ => v.2.2.2.2 (stage_mono (.inr l) _ v.2.2.2.1)),zero_stretch]
    exact zle _
  have a : ∀ w {m r}, m ≤ r → Q w m → Q w r :=
    fun _ {_ _} l => excess_mono (partD W n) (partL _ _)
      (fun w {_ _} => part_mono _ _ w) l
  have thin : Thin (Swept (selectCells P Q (windows M))) k := by
    apply selected_budget d e (windowsD M) windowsL (windowsS M) (partD W n)
      (fun _ _ _ => partL _ _ _ _) (partS _ _) k (plus j k) a
      (fun _ {_ _} _ _ => id) _ b
    rintro w m ⟨_,l,z⟩
    unfold Q Excess at z
    rw [stretch_zero,stretch_assoc] at z
    apply cancel_stretch (n:=lo w)
    rw [stretch_swap,window_size l,stretch_swap _ _ (lo w),stretch_assoc]
    exact stretch_mono _ (.inr z)
  apply byContradiction
  intro h
  apply (large_iff _ _).mp u
  apply thin.sub
  intro x v
  obtain ⟨m,r⟩ := not_forall.mp (fun p => h ⟨n,x,v,p⟩ : ¬DenseWord W j n (Cyl x n))
  have q : Q (Cyl x n) m := by
    unfold Q Excess
    rw [stretch_zero]
    exact (total _ _).resolve_left r
  have s : Stop P (Cyl x n) := by
    rw [Stop,show lo (Cyl x n) = n from lo_tab _ _]
    exact ⟨⟨x,rfl⟩,lo_tab _ _,fun i l e =>
      ne_of_lt l ((lo_tab _ _).symm.trans e)⟩
  exact ⟨_,plus (lo (Cyl x n)) m,⟨s,leP _ _,a _ (leQ _ _) q⟩,own x n⟩

end IU873
