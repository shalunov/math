import CutLimits1796

/-! Recover every rational Dedekind cut of the quotient, including cuts
which have no ground real as a parameter of the hull. -/
noncomputable section
namespace IU1796
open Cardinal Filter Topology IU1631 IU1794 IU1794.Extension
universe u

def Lower (p : ℚ → Prop) : Prop :=
  (∃ q, p q) ∧ (∃ q, ¬p q) ∧ (∀ a b, a < b → p b → p a) ∧
  ∀ a, p a → ∃ b, a < b ∧ p b

theorem lower_real {p : ℚ → Prop} : Lower p ↔ ∃ x : ℝ, ∀ q, p q ↔ (q : ℝ) < x := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,down,up⟩
    let S := (fun q : ℚ => (q : ℝ)) '' {q | p q}
    have sn : S.Nonempty := ⟨a,a,ha,rfl⟩
    have sb : BddAbove S := by
      refine ⟨b,?_⟩
      rintro _ ⟨c,hc,rfl⟩
      exact Rat.cast_le.mpr (le_of_not_gt fun e => hb (down b c e hc))
    refine ⟨sSup S,fun q => ?_⟩
    rw [lt_csSup_iff sb sn]
    constructor
    · intro h
      obtain ⟨c,g,hc⟩ := up q h
      exact ⟨c,⟨c,hc,rfl⟩,Rat.cast_lt.mpr g⟩
    · rintro ⟨_,⟨c,hc,rfl⟩,h⟩
      exact down q c (Rat.cast_lt.mp h) hc
  · rintro ⟨x,e⟩
    obtain ⟨a,ha⟩ := exists_rat_lt x
    obtain ⟨b,hb⟩ := exists_rat_gt x
    refine ⟨⟨_,(e a).mpr ha⟩,⟨b,fun hh => (e b).mp hh |>.not_ge hb.le⟩,
      fun c d g h => (e c).mpr ((Rat.cast_lt.mpr g).trans ((e d).mp h)),?_⟩
    intro q h
    obtain ⟨r,k,l⟩ := exists_rat_btwn ((e q).mp h)
    exact ⟨_,Rat.cast_lt.mp k,(e r).mpr l⟩

variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {F : Subfield ℝ}

def test (h : Model G κ θ) (sl : Slots M B) (w : World G) (n : ℕ) (q : ℚ) : Prop :=
  Belongs (value G (checked B (index.symm (n,q))) (h.omega.1 _ (sl.1 _))) w

def ArrayCut (h : Model G κ θ) (sl : Slots M B) (w : World G) : Prop :=
  Belongs w (value G (Power.name B ℵ₀) h.reals.choose) ∧ ∀ n, Lower (test h sl w n)

def SingleCut (h : Model G κ θ) (sl : Slots M B) (w : World G) : Prop :=
  ArrayCut h sl w ∧ ∀ n q, test h sl w n q ↔ test h sl w 0 q

theorem arrays {h : Model G κ θ} {sl : Slots M B} (w : World G) :
    ArrayCut h sl w ↔ ∃! s, Cells h sl w s := by
  constructor
  · intro hw
    choose s e using fun n => lower_real.mp (hw.2 n)
    refine ⟨s,⟨hw.1,e⟩,fun t ht => ?_⟩
    funext n
    apply le_antisymm
    · exact le_of_forall_rat_lt_imp_le fun q hq => ((e n q).mp ((ht.2 n q).mpr hq)).le
    · exact le_of_forall_rat_lt_imp_le fun q hq => ((ht.2 n q).mp ((e n q).mpr hq)).le
  · rintro ⟨s,hs,_⟩
    exact ⟨hs.1,fun n => lower_real.mpr ⟨s n,hs.2 n⟩⟩

theorem all_scalars (h : Model G κ θ) (sl : Slots M B)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (w : World G) :
    SingleCut h sl w ↔ ∃ x : F, repr h sl hf x = w := by
  constructor
  · intro e
    obtain ⟨x,k⟩ := lower_real.mp (e.1.2 0)
    have hw : Cells h sl w (fun _ => x) := ⟨e.1.1,fun n q => (e.2 n q).trans (k q)⟩
    have hx := (scalar_iff h sl hf x).mpr ⟨w,hw,fun _ k => cells_unique h sl k hw⟩
    exact ⟨⟨x,hx⟩,cells_unique h sl (reads_repr h sl hf _) hw⟩
  · rintro ⟨x,rfl⟩
    have e := reads_repr h sl hf x
    exact ⟨⟨e.1,fun n => lower_real.mpr ⟨_,e.2 n⟩⟩,
      fun n q => (e.2 n q).trans (e.2 0 q).symm⟩

def cutEquiv (h : Model G κ θ) (sl : Slots M B) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) :
    F ≃ {w : World G // SingleCut h sl w} :=
  Equiv.ofBijective (fun x => ⟨repr h sl hf x,(all_scalars h sl hf _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ e => inj_repr h sl hf (congrArg Subtype.val e),
      fun w => by
        obtain ⟨x,hx⟩ := (all_scalars h sl hf _).mp w.property
        exact ⟨x,Subtype.ext hx⟩⟩

theorem internal_limit (h : Model G κ θ) (sl : Slots M B)
    (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (hc : Converges G)
    (w : World G) (hw : ArrayCut h sl w) :
    ∃ s, Cells h sl w s ∧ (RatCauchy s → ∃! x : F, Tendsto s atTop (𝓝 x.val)) := by
  obtain ⟨s,e,_⟩ := (arrays w).mp hw
  exact ⟨s,e,complete_on_codes hf hc ((cells_iff h sl s).mpr
    ⟨w,e,fun _ g => cells_unique h sl g e⟩)⟩

end IU1796
