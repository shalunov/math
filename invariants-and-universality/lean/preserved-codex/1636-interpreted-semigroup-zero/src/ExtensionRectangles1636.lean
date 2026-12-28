import ExtensionMeasurable1636

/-! Pulling a named open back by arbitrary internal labels gives an
internal countable union of rectangles. Each cylinder weight can be
absorbed into the left factor. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
  {K M : Obj U}

def mixNat (f : ℕ → A) (i : Name A) := ⨆ n, beq i (num n) ⊓ f n

theorem mix_stable (f : ℕ → A) : Stable (mixNat f) :=
  Stable.any fun _ => (Stable.eq _).and (Stable.const _)
theorem mix_num (f : ℕ → A) (n : ℕ) : mixNat f (num n) = f n := by
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le n (le_inf reflN le_rfl))
  by_cases e : n = j
  · subst j;exact inf_le_right
  · exact inf_le_left.trans ((num_ne e).le.trans bot_le)

theorem countable_rect (hm : RectangleSigma K M)
    (f g : ℕ → Name A → A) (hf : ∀ n, Stable (f n)) (hg : ∀ n, Stable (g n)) :
    Good U K M (fun x y => ⨆ n, f n x ⊓ g n y) := by
  let l (i x : Name A) := mixNat (fun n => f n x) i
  let r (i y : Name A) := mixNat (fun n => g n y) i
  have hl (i) : Stable (l i) := Stable.any fun n => (Stable.const _).and (hf n)
  have hr (i) : Stable (r i) := Stable.any fun n => (Stable.const _).and (hg n)
  have h := countable_good U hm (d := fun i x y => l i x ⊓ r i y)
    (fun _ _ => (mix_stable _).and (mix_stable _))
    (fun i _ => (hl i).and (Stable.const _)) (fun i _ => (Stable.const _).and (hr i))
    (fun i _ => rect_good U hm (hl i) (hr i))
  simpa only [l,r,mix_num] using h

def side (k : Fin 2) (c : Cyl) (x : RealName A) :=
  ⨅ a : c, (if a.val.1 = k then lit (x a.val.2.1) a.val.2.2 else ⊤)

theorem read_stable (F : Name A) (n : ℕ) : Stable (fun x => realRead F x n) :=
  fun _ _ => (read_congr (G := F) le_rfl n).le.trans inf_le_right

theorem side_stable (F : Name A) (k : Fin 2) (c : Cyl) :
    Stable (fun x => side k c (realRead F x)) := by
  unfold side
  refine Stable.all fun a => ?_
  by_cases e : a.val.1 = k
  · simp only [e,ite_true,lit]
    cases a.val.2.2
    · exact (read_stable _ _).not
    · exact read_stable _ _
  · simp only [e,ite_false];exact Stable.const _

theorem hit_sides (c : Cyl) (x y : RealName A) :
    hit c (two x y) = side 0 c x ⊓ side 1 c y := by
  unfold hit side
  refine le_antisymm (le_inf (le_iInf fun a => ?_) (le_iInf fun a => ?_))
    (le_iInf fun a => ?_)
  · refine (iInf_le _ a).trans ?_
    by_cases h : a.val.1 = 0
    · simp only [two,h,ite_true,le_refl]
    · rw [ite_eq_right h];exact le_top
  · refine (iInf_le _ a).trans ?_
    by_cases h : a.val.1 = 1
    · simp only [two,h,one_ne_zero,ite_false,ite_true,le_refl]
    · rw [ite_eq_right h];exact le_top
  · rcases (show a.val.1 = 0 ∨ a.val.1 = 1 by omega) with h|h
    · refine (inf_le_left.trans (iInf_le _ a)).trans ?_
      simp only [two,h,ite_true,le_refl]
    · refine (inf_le_right.trans (iInf_le _ a)).trans ?_
      simp only [two,h,one_ne_zero,ite_false,ite_true,le_refl]

theorem open_good (hm : RectangleSigma K M) (w : Cyl → A) (F G : Name A) :
    Good U K M (fun x y => openValue w (two (realRead F x) (realRead G y))) := by
  obtain ⟨r,hr⟩ := exists_surjective_nat Cyl
  have h := countable_rect U hm (fun n x => w (r n) ⊓ side 0 (r n) (realRead F x))
    (fun n y => side 1 (r n) (realRead G y))
    (fun _ => (Stable.const _).and (side_stable _ _ _)) (fun _ => side_stable _ _ _)
  refine h.transfer fun x y => iff_of_eq (congrArg U.holds ?_)
  simp only [openValue,hit_sides,inf_assoc]
  exact hr.iSup_comp (fun c => w c ⊓ (side 0 c (realRead F x) ⊓ side 1 c (realRead G y)))
end IU.Model1636.Extension
