import IU873Spill
/-! Every point on the bad chart is covered by the sum of the two
budgets. All mass comparisons use one and the same padded program p. -/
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

variable {j K : N M}

theorem spill_sub (x : ¬OpenAt W 0 s) (B r : Real M) (p J n m : N M) (a) :
    Spill B r W p (Cyl s J) n m a → outside B W p J (Cyl r n) m a := by
  rintro ⟨v,t⟩
  have u := agreeCyl v.2.1
  have b := (stageL W 0 J).neg _ _ u (fun h => x (stage_open _ h))
  refine ⟨raw_covers B p (Cyl r n) (Cyl s J) m a ?_,t,b⟩
  rwa [match_word]

theorem surge_of_leak (x : ¬OpenAt W 0 s) (b : BoundedBy B p K r)
    (h : Leak B r W p (Cyl s J) 1 j n) : Surge B W p J j K (Cyl r n) := by
  have z : lo (Cyl r n) = n := lo_tab _ _
  refine ⟨fun m => by rw [z]; exact raw_bound b n m,?_⟩
  obtain ⟨m,_,e⟩ := h
  have a := size_mono (spillR _ _ _ _ _ _ _)
    (fun v => outsideD B W p J (Num.const _) (Num.const _) v) m (spill_sub x B r p J n m)
  refine ⟨m,?_⟩
  unfold Excess
  rw [stretch_zero,z,ps,stretch_s]
  rw [stretch_add] at e
  exact tll e (sum_mono (stretch_mono _ a) (stretch_mono _ a))

theorem flooded_stop (c : Recovers B G p q s r)
    (t : ∃ n, Surge B W p J j K (Cyl r n)) : flooded B W p J j K s := by
  obtain ⟨i,v⟩ := stop_exists (surgeD _ _ _ _ _ _) r t
  obtain ⟨m,h⟩ := v.2.1.2
  have b : preimage B (unword (Cyl r i)) p (cp 0 0) (lo (Cyl r i)) s := by
    exact ⟨fun _ l => (lt0 _ (by rwa [lo_cp] at l)).elim,traces_own c i⟩
  obtain ⟨k,e⟩ := (matches_union _ _ _ _ _ _).mp b
  let n := plus (lo (Cyl r i)) (plus m k)
  have g : m ≤ n := ll (leP _ _) (leQ _ _)
  have u : k ≤ n := ll (leQ _ _) (leQ _ _)
  exact ⟨_,n,⟨v,leP _ _,excess_mono (outsideD B W p J) (outsideL _ _ _ _)
    (fun w {_ _} => outside_mono _ _ _ _ w) g h⟩,matches_mono _ _ _ _ _ u _ e⟩

theorem dichotomy (g : Borel G C) (d : PieceDomain B G p q W) (c : Recovers B G p q s r)
    (a : ¬ OpenAt W 0 s) (b : BoundedBy B p K r)
    (bad : ¬TLe s (IU873.Machine.jump (join B r))) (J j : N M) :
    faint B W p J j s ∨ flooded B W p J j K s := by
  by_cases h : faint B W p J j s
  · exact .inl h
  obtain ⟨k,u⟩ := locked_eventually g d c a J
  have e := crosses_of_not_faint c a h u
  obtain ⟨n,_,v⟩ := IU873.Machine.chart_obstruction g c d bad _ _ _ _ e 0
  exact .inr (flooded_stop c ⟨n,surge_of_leak a b v⟩)

theorem no_bounded_chart (g : Borel G C) (k K : N M) (t : Large W k)
    (h : ∀ a, ¬ OpenAt W 0 a → Problem B G (BoundedBy B p K) p q a) : False := by
  have d : PieceDomain B G p q W := by
    intro a u
    obtain ⟨r,_,c,_⟩ := h a u
    exact ⟨r,c⟩
  obtain ⟨J,j⟩ := near_stage W 0 (reserve (S k) K)
  apply (large_iff _ _).mp t
  apply ((faint_thin B W p J (S k)).either (flooded_thin j B p)).sub
  intro a u
  obtain ⟨r,e,c,b⟩ := h a u
  exact dichotomy g d c u e b J (S k)

end IU873
