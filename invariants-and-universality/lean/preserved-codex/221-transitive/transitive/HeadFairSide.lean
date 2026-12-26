import HeadBanUnion

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

def FairStrategy (e : Numbering A) (a : Samples A) (f : Output A hS) (B : U) (b : ℕ) :=
  ∃ s : HistFn, seqCode s ∈ M ∧ ∀ p : Moves Z, Follows s 0 p.fn → fairWin e a f B b p

/-- For any domain in M, either I can give the entire list against
every internal sequence of bans, or one small coded open covers the
domain. No enumeration of strategies, domains or classes is required. -/
theorem fair_alternative (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) {B : U} (hB : B ∈ M) (b : ℕ) :
    FairStrategy e a f B b ∨
      ∃ U : Set Tape, IsOpen U ∧ OpenTape Z U ∧ fairHaar U ≤ ((2 : ℝ≥0∞)^b)⁻¹ ∧
        ∀ r : R M, IU1082.real r.val ∈ B → r.val ∈ U := by
  obtain ⟨W,_,hw,h⟩ := fairGame ad e a f hB b
  rcases h with h|h
  · obtain ⟨s,hs,win⟩ := h.response Z
    refine .inl ⟨s,hs,fun p hp => ?_⟩
    have hm : seqCode p.fn ∈ M := (Games Z).toBox.mem p
    obtain ⟨q,hq,he⟩ := (hw _).mp ((win p.fn hm hp).mpr rfl)
    have he' : q = p := map_ext fun i => congrFun (move_inj he) i
    exact he' ▸ hq
  · obtain ⟨s,hs,win⟩ := h.response Z
    refine .inr ⟨allBans M s b,allBans_open _ _ _,allBans_code Z hs b,
      allBans_bound _ _ _,fun r hr => ?_⟩
    obtain ⟨t,ht⟩ := responseList e a f cnt r
    obtain ⟨p,hp,hx,hy,odd⟩ := twinPlay hs r t
    have hm : seqCode p.fn ∈ M := (Games Z).toBox.mem p
    by_contra avoid
    have eq : sampleTape p.fn = r.val := congrArg Subtype.val hx
    have clean' : clean b p.fn := by
      intro n
      rw [odd,eq]
      exact fun h => avoid ⟨n,r,t,h⟩
    have w : fairWin e a f B b p := by
      refine ⟨eq.symm ▸ hr,clean',?_⟩
      rwa [hx,hy]
    exact Nat.one_ne_zero ((win p.fn hm hp).mp ((hw _).mpr ⟨p,w,rfl⟩))

/-- Any internal domain containing the M-points of a coded closed set
whose cylinder measure exceeds the budget admits the first strategy. -/
theorem fair_on_closed (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) {B : U} (hB : B ∈ M) (b : ℕ)
    {K : Set Tape} (hK : OpenTape Z Kᶜ) (mass : ((2 : ℝ≥0∞)^b)⁻¹ < fairHaar K)
    (inside : ∀ r : R M, r.val ∈ K → IU1082.real r.val ∈ B) :
    FairStrategy e a f B b := by
  apply (fair_alternative ad e a cnt f hB b).resolve_right
  rintro ⟨U,_,hu,cost,sub⟩
  apply mass.not_ge
  refine (measure_mono ?_).trans cost
  intro x hx
  by_contra miss
  obtain ⟨r,hk,hr⟩ := tapes_outside hK hu (x:=x) (not_not_intro hx) miss
  exact hr (sub r (inside r (not_not.mp hk)))

theorem fair_strategy (ad : AD M) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    FairStrategy e a f (Box.real Z).set 1 := by
  apply fair_on_closed ad e a cnt f (Box.real Z).ok 1 (K:=univ)
  · exact ⟨⟨∅,Z.empty⟩,fun _ => by simp [opens]⟩
  · norm_num
  · exact fun r _ => ((Box.real Z).spec _).mpr ⟨r,rfl⟩

end InternalRHead
