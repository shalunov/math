import FirstJump.Internal.Shifted
import FirstJump.BoundInternal

/-! Preserve the full seed and the original conditioning cylinder when
passing from the selected high-probability rows to the closed core. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal RR.Internal.Reading
open RR.Internal.Listing.Lottery.Shift (whole)
open FirstJump.Internal.Shifted (NearFull conditioned_count hundred two five six)
open FirstJump.BoundInternal (numeral cut_of_ninety_nine)
noncomputable section
namespace FirstJump.CylinderReceiver
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500

/-- Mark all words of length l outside the prescribed cylinder, in addition
to the original open set. Every stage inside the cylinder is unchanged. -/
theorem saturate (U Y : Real M) (l : N M) :
    ∃ V, (∀ n, amt (stage V 0 n) Y l n = amt (stage U 0 n) Y l n) ∧
      ∀ s, ¬OpenAt V 0 s → Agree Y s l ∧ ¬OpenAt U 0 s := by
  let z := (Num.norm (V.root M)).hi
  obtain ⟨V,v⟩ := mark_set
    (fun _ u => Mark U 0 u ∨ lo u = l ∧ ¬Agree Y (sample u) l)
    ((markD (RV.const U) (Num.const 0) z).or ((z.lo.eq (Num.const l)).and
      (agreeD (RV.const Y) (sampleD z) (Num.const l)).neg))
  refine ⟨V,fun n => amt_eq ?_,fun s h => ⟨?_,?_⟩⟩
  · intro s a
    constructor
    · rintro ⟨u,b,c,t⟩
      refine ⟨u,b,((v _ _).mp c).resolve_right ?_,t⟩
      rintro ⟨e,g⟩
      have d := t.same (sample_mem _)
      rw [e] at d
      exact g (fun i k => (a i k).trans (d i k))
    rintro ⟨u,b,c,t⟩
    exact ⟨u,b,(v _ _).mpr (.inl c),t⟩
  · apply not_not.mp
    intro e
    apply h
    refine ⟨Cyl s l,(v _ _).mpr (.inr ⟨lo_tab _ _,fun g => e ?_⟩),own _ _⟩
    have a := agreeCyl (sample_mem (Cyl s l))
    exact fun i k => (g i k).trans (a i k).symm
  rintro ⟨u,c,t⟩
  exact h ⟨u,(v _ _).mpr (.inl c),t⟩

theorem cut {P : Real M → Prop} {w : N M} (q : NearFull P w) :
    ∃ V, ¬Cut true V (numeral M 6) (sample w) (lo w) ∧
      ∀ s, ¬OpenAt V 0 s → P s := by
  obtain ⟨U,k,u,m⟩ := q
  obtain ⟨V,v,t⟩ := saturate U (sample w) (lo w)
  refine ⟨V,cut_of_ninety_nine ?_,fun s e => u s (t s e).1 (t s e).2⟩
  intro n l
  have positive : 0 < amt universeSet (sample w) (lo w) n := by
    obtain ⟨j,rfl⟩ := apart l
    rw [conditioned_count _ _ (univR M)]
    change 0 < size universeSet j
    rw [whole]
    exact pow_pos _
  have e : hundred M = numeral M 100 := by
    simp only [hundred,six,five,two,pow,show (1 : N M) = S 0 from rfl,
      stretch_s,stretch_zero,ps,p0,numeral]
  rw [v n,← e]
  apply (total _ _).resolve_left
  intro h
  have g := ll (m n l) (stretch_mono k h)
  apply nlt g
  generalize stretch _ k = a
  have z := strictR a positive
  rwa [p0] at z

end FirstJump.CylinderReceiver
