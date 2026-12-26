import GenericHulls1794
/-! Truth for arbitrary joins and meets in a generic filter on the ground
fragment. Large quantifiers include the entire public well-founded name type. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}

theorem Generic.inf (G : Generic M B) {a b : B} :
    G.holds (a ⊓ b) ↔ G.holds a ∧ G.holds b :=
  ⟨fun h => ⟨G.mono inf_le_left h,G.mono inf_le_right h⟩, fun h => G.meet h.1 h.2⟩

theorem Generic.noCompl (G : Generic M B) {a : B} (h : G.holds aᶜ) : ¬G.holds a := by
  intro ha
  exact G.bot (G.mono inf_compl_eq_bot.le (G.meet ha h))

abbrev Predicate (B : Type u) [CompleteBooleanAlgebra B] :=
  (M : Hull.{u}) → Generic M B → Prop
def Truth (b : B) (P : Predicate B) : Prop :=
  ∀ᶠ M in club, ∀ G : Generic M B, G.holds b ↔ P M G

namespace Truth
variable {a b : B} {P Q : Predicate B}

theorem atom (b : B) : Truth b (fun _ G => G.holds b) :=
  Eventually.of_forall fun _ _ => Iff.rfl

theorem and (h : Truth a P) (k : Truth b Q) :
    Truth (a ⊓ b) (fun M G => P M G ∧ Q M G) := by
  unfold Truth at *
  filter_upwards [h,k] with M hM kM G
  exact G.inf.trans (and_congr (hM G) (kM G))

theorem neg (h : Truth a P) : Truth aᶜ (fun M G => ¬P M G) := by
  unfold Truth at *
  filter_upwards [h,has ({a,aᶜ} : Set B)] with M hm hs G
  rw [← hm G]
  refine ⟨G.noCompl,fun hn => ?_⟩
  have ht : sSup ({a,aᶜ} : Set B) = ⊤ := by rw [sSup_insert,sSup_singleton,sup_compl_eq_top]
  obtain ⟨x,hx,_,h'⟩ := G.joins _ hs (G.mono ht.ge G.top)
  rcases Set.mem_insert_iff.mp hx with rfl|hx
  · exact (hn h').elim
  · exact (Set.mem_singleton_iff.mp hx) ▸ h'

theorem imp (h : Truth a P) (k : Truth b Q) :
    Truth (a ⇨ b) (fun M G => P M G → Q M G) := by
  unfold Truth at *
  have hc := neg (atom a)
  unfold Truth at hc
  filter_upwards [h,k,hc] with M hM kM hn G
  rw [← hM G,← kM G]
  refine ⟨fun hi ha => G.mono (le_himp_iff.mp le_rfl) (G.meet hi ha),fun hi => ?_⟩
  rw [himp_eq]
  by_cases ha : G.holds a
  · exact G.mono le_sup_left (hi ha)
  · exact G.mono le_sup_right ((hn G).mpr ha)

theorem some {α : Type (u+1)} {f : α → B} {R : α → Predicate B}
    (h : ∀ i, Truth (f i) (R i)) :
    Truth (⨆ i, f i) (fun M G => ∃ i, Own M i ∧ R i M G) := by
  have H : ∀ᶠ M in club, ∀ b : B, Has M b → b ∈ Set.range f → ∃ i, Own M i ∧ f i = b := by
    apply diagonalS
    intro b
    by_cases hb : b ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hb
      exact (own i).mono fun _ hi _ => ⟨_,hi,rfl⟩
    · exact Eventually.of_forall fun _ h' => (hb h').elim
  unfold Truth at *
  filter_upwards [H,has (Set.range f),diagonal h] with M hw hs hm G
  constructor
  · intro ht
    obtain ⟨b,hb,hbm,hb'⟩ := G.joins _ hs ht
    obtain ⟨i,hi,rfl⟩ := hw b hbm hb
    exact ⟨_,hi,(hm i hi G).mp hb'⟩
  · rintro ⟨i,hi,hr⟩
    exact G.mono (le_iSup f i) ((hm i hi G).mpr hr)

theorem all {α : Type (u+1)} {f : α → B} {R : α → Predicate B}
    (h : ∀ i, Truth (f i) (R i)) :
    Truth (⨅ i, f i) (fun M G => ∀ i, Own M i → R i M G) := by
  have k := (some fun i => (h i).neg).neg
  rw [← compl_iInf,compl_compl] at k
  unfold Truth at *
  filter_upwards [k] with M hm G
  rw [hm G]
  simp only [not_exists, not_and, not_not]

theorem someS {α : Type u} {f : α → B} {R : α → Predicate B}
    (h : ∀ i, Truth (f i) (R i)) :
    Truth (⨆ i, f i) (fun M G => ∃ i, Has M i ∧ R i M G) := by
  have k := some fun i : ULift.{u+1} α => h i.down
  rw [show (⨆ i : ULift.{u+1} α, f i.down) = ⨆ i, f i from
    le_antisymm (iSup_le fun i => le_iSup f i.down)
      (iSup_le fun i => le_iSup_of_le (ULift.up i) le_rfl)] at k
  unfold Truth at *
  filter_upwards [k] with M hm G
  exact (hm G).trans ⟨fun ⟨i,hi,h'⟩ => ⟨i.down,hi,h'⟩,fun ⟨i,hi,h'⟩ => ⟨ULift.up i,hi,h'⟩⟩

theorem allS {α : Type u} {f : α → B} {R : α → Predicate B}
    (h : ∀ i, Truth (f i) (R i)) :
    Truth (⨅ i, f i) (fun M G => ∀ i, Has M i → R i M G) := by
  have k := (someS fun i => (h i).neg).neg
  rw [← compl_iInf,compl_compl] at k
  unfold Truth at *
  filter_upwards [k] with M hm G
  rw [hm G]
  simp only [not_exists, not_and, not_not]

theorem yes (h : Truth a P) (ha : a = ⊤) : ∀ᶠ M in club, ∀ G : Generic M B, P M G :=
  (show ∀ᶠ M in club, ∀ G : Generic M B, G.holds a ↔ P M G from h).mono
    fun _ hm G => (hm G).mp (G.mono ha.ge G.top)

theorem no (h : Truth a P) (ha : a = ⊥) : ∀ᶠ M in club, ∀ G : Generic M B, ¬P M G :=
  (show ∀ᶠ M in club, ∀ G : Generic M B, G.holds a ↔ P M G from h).mono
    fun _ hm G hp => G.bot (G.mono ha.le ((hm G).mpr hp))

end Truth
end IU1794.Extension
end
