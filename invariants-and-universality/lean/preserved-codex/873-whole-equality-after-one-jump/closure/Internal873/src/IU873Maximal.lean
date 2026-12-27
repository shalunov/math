import IU873Ratios
/-! The maximal inequality simultaneously for all internal programs.
The unrestricted preimage dominates every cylinder restriction, including
ones chosen after seeing the compact piece. -/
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

theorem high_thin (B : Real M) (p r : N M) :
    Thin (fun a => ¬BoundedBy B p r a) r := by
  let F := raw B p
  let Q := Excess F r 0
  let P := High B p r
  have d : LocalPred M P := fun w => highD B (Num.const _) (Num.const _) w
  have e : GateD Q := fun w m => excessD (rawD B p) (Num.const _) (Num.const _) w m
  have a : ∀ w {m n}, m ≤ n → Q w m → Q w n :=
    fun _ {_ _} l => excess_mono (rawD B p) (readersL _ _ _) (fun w {_ _} h => readers_mono _ _ _ w h) l
  have b := select_coherent d e (rawD B p) (fun _ _ _ => readersL _ _ _ _ _) (readersS _ _ _)
  have t : Thin (Swept (selectCells P Q (windows M))) r := by
    apply selected_budget d e (windowsD M) windowsL (windowsS M) (rawD B p)
      (fun _ _ _ => readersL _ _ _ _ _) (readersS _ _ _) r 0 a
      (fun _ {_ _} _ _ => id) _ (trivial_budget b)
    rintro w m ⟨_,l,u⟩
    apply cancel_stretch (n:=lo w)
    rw [stretch_swap,window_size l,stretch_zero]
    unfold Q Excess at u
    rw [p0] at u
    exact .inr u
  apply t.sub
  intro z h
  obtain ⟨i,v⟩ := stop_exists d z (by simpa only [BoundedBy,not_forall,not_not] using h)
  obtain ⟨m,s⟩ := v.2.1
  exact ⟨_,plus (lo (Cyl z i)) m,⟨v,leP _ _,a _ (leQ _ _) s⟩,own z i⟩

theorem typical_fair (ad : AD M) (B : Real M) : Fair M (Typical B) := by
  apply (fair_iff _).mpr
  intro k
  let F := fun p z => ¬ BoundedBy B p (plus k (S p)) z
  have d : ChoiceDef M F :=
    fun p a => (boundedD B p ((Num.const _).add p.s) a).neg
  apply (thin_sum (k:=k) ad d (fun i => high_thin B i _)).sub
  intro a h
  obtain ⟨p,e⟩ := not_forall.mp h
  exact ⟨p,fun v => e ⟨_,v⟩⟩

theorem raw_bound {B a : Real M} {p r : N M} (v : BoundedBy B p r a) (n m : N M) :
    stretch (size (raw B p (Cyl a n) m) m) n ≤ stretch (pow m) r := by
  apply (total _ _).resolve_right
  intro t
  apply v n
  refine ⟨m,?_⟩
  unfold Excess
  rw [show lo (Cyl a n) = n from lo_tab _ _,p0]
  exact t

theorem raw_covers (B : Real M) (p w τ m : N M) (a) :
    matchesAt B (unword w) p τ (lo w) m a → raw B p w m a := by
  intro h
  refine ⟨?_,?_,h.2.2⟩
  · rw [lo_cp];exact zle _
  intro i l
  rw [lo_cp] at l
  exact (lt0 _ l).elim

theorem all_cylinder_bounds (B : Real M) (ad : AD M) :
    Fair M fun a => ∀ p, ∃ r, ∀ τ n m,
      stretch (totalCount B a p τ n m) n ≤ stretch (pow m) r := by
  apply fair_mono (typical_fair ad B)
  intro a h p
  obtain ⟨r,e⟩ := h p
  refine ⟨r,fun τ n m => ll (stretch_mono _ ?_) (raw_bound e n m)⟩
  apply size_mono (fun v => matchesD _ _ _ _ _ (Num.const _) v)
    (fun v => rawD _ _ (Num.const _) (Num.const _) v)
  intro z t
  apply raw_covers B p (Cyl a n) τ
  rw [show lo (Cyl a n) = n from lo_tab _ _]
  refine ⟨t.1,t.2.1,fun i l => ?_⟩
  rw [← agreeCyl (unword_cyl (Cyl a n)) i l]
  exact t.2.2 i l

end IU873
