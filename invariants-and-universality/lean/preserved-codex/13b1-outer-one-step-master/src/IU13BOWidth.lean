import IU13BOAbsolute

/-! Predensity for every total label function extending the chosen
assignment, in any world containing the original commitments. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {a : Assignment} {e : Search.Enum} {v : ℕ → Second} {T Y : Z} {k : ℕ} {s : Stem}
variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
    {K : Set P.Conditions} {F : C → C} {D : Z}

def Wide (a : Assignment) (Y : Z) :=
  ∀ L : C → C, Respects L a → ∀ b : Second, ∃ c, sndCode c ∈ Y ∧ Second.Compatible L b c

theorem wide_iff (eq : range (sndCode ∘ v) = Y) :
    Wide a Y ↔ ¬ Bad a v := by
  constructor
  · rintro h ⟨L,r,b,no⟩
    obtain ⟨c,m,u⟩ := h L r b
    rw [← eq] at m
    obtain ⟨i,w⟩ := mem_range.mp m
    rw [← snd_inj w] at u
    exact no i u
  · intro h L r b
    by_contra none
    exact h ⟨L,r,b,fun i l => none ⟨v i,eq ▸ mem_range.mpr ⟨i,rfl⟩,l⟩⟩

theorem wide_from_code (A : Assigned g.P) (sep : Separates g.M) (rep : Replaces g.M)
    (ha : graph a ∈ g.P.carrier) (hv : tape (serial v) ∈ g.M)
    (eq : range (sndCode ∘ v) = Y) (cov : Covers a Y) (safe : Safe g.M a Y) :
    Wide a Y := by
  obtain ⟨_,e,en,_,T,mt,tr,_,_,h⟩ := search_tree A sep rep ha hv eq cov
  have cv (i) : Dom a (v i) :=
    cov (v i) (eq ▸ (mem_range.mpr ⟨i,rfl⟩ : sndCode (v i) ∈ range (sndCode ∘ v)))
  exact (wide_iff eq).mpr fun l =>
    h.mp ((path_absolute sep rep mt tr).mp ((bad_iff_path en tr cv).mp l)) safe

theorem Wide.world {W : Z} (h : Wide a Y) (sub : Y ⊆ seconds W)
    {L : C → C} (r : Respects L a) : Predense W L Y := by
  intro b l
  obtain ⟨c,m,p⟩ := h L r b
  exact ⟨c,m,compatible_of l (second_iff.mp (sub m)) p⟩

theorem enlarged (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M)
    (sep : Separates M) (rep : Replaces M) (hg : Generic P K) (u : Align P K F)
    (hy : Y ∈ extension P K) (anti : Anti (extension P K) F Y)
    (pred : Predense (extension P K) F Y) :
    ∃ v a, range (sndCode ∘ v) = Y ∧ tape (serial v) ∈ M ∧ Carries P K a ∧
      Covers a Y ∧ ¬ Escape M v a ∧ Wide a Y ∧
      ∀ W : Z, (∀ x, tape x ∈ M → tape x ∈ W) →
        ∀ L, Respects L a → Predense W L Y := by
  obtain ⟨v,a,eq,hv,ka,cov,_,e,en,_,T,mt,tr,_,stop⟩ :=
    stage_search A B U sep rep hg u hy anti pred
  have cv (i) : Dom a (v i) :=
    cov (v i) (eq ▸ (mem_range.mpr ⟨i,rfl⟩ : sndCode (v i) ∈ range (sndCode ∘ v)))
  let g : Ground := ⟨M,P,B,U⟩
  have h : Wide a Y := (wide_iff eq).mpr fun l =>
    stop ((path_absolute (g := g) sep rep mt tr).mp ((bad_iff_path en tr cv).mp l))
  refine ⟨v,a,eq,hv,ka,cov,escape_false (g := g) sep rep mt tr en cv stop,h,?_⟩
  intro W old L r
  apply h.world _ r
  intro z hz
  obtain ⟨b,rfl⟩ := mem_range.mp (anti.1 hz)
  exact second_iff.mpr fun x hx => old _ ((legal_equiv A B U
    (decision_clauses (P := P) B sep) hg _).mp b.property x hx)

end IU13B.Outer
