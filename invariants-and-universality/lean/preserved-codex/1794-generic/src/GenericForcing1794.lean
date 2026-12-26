import ExtensionModel1794

/-! Start with ordinary generic filters on conditions. Work with the
positive part of a complete algebra or the actual poset Add(ω,κ). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonGround EastonBV EastonBV.Name IU1631 IU1637Cohen
universe u
variable {B P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ : Cardinal.{u}}

def Dense (s : Set P) := ∀ p : P, ∃ q ∈ s, q ≤ p

structure FilterOn (M : Hull.{u}) (P : Type u) [Preorder P] where
  carrier : Set P
  inside : ∀ p ∈ carrier, Has M p
  nonempty : carrier.Nonempty
  upward : ∀ p ∈ carrier, ∀ q : P, Has M q → p ≤ q → q ∈ carrier
  directed : ∀ p ∈ carrier, ∀ q ∈ carrier, ∃ r ∈ carrier, r ≤ p ∧ r ≤ q
  meets : ∀ s : Set P, Has M s → Dense s → ∃ p ∈ carrier, p ∈ s

theorem filter_exists [Nonempty P] :
    ∀ᶠ M in club, M.Countable → Nonempty (FilterOn M P) := by
  classical
  have h : ∀ᶠ M in club, ∀ s : Set P, Has M s → ∀ p : P, Has M p →
      ∃ q : P, Has M q ∧ q ≤ p ∧ (Dense s → q ∈ s) := by
    apply diagonalS
    intro s
    apply diagonalS
    intro p
    by_cases hd : Dense s
    · obtain ⟨q,hq,hqp⟩ := hd p
      exact (has q).mono fun _ hm => ⟨_,hm,hqp,fun _ => hq⟩
    · exact (has p).mono fun _ hm => ⟨_,hm,le_rfl,fun h' => (hd h').elim⟩
  let p₀ := Classical.arbitrary P
  filter_upwards [h,has p₀,has (∅ : Set P)] with M hm hp₀ he hc
  let S := {s : Set P | Has M s}
  have hs : S.Countable := hc.preimage small_inj
  obtain ⟨e,he'⟩ := hs.exists_eq_range ⟨_,he⟩
  have he'' (n : ℕ) : Has M (e n) := by
    change e n ∈ S
    rw [he']
    exact ⟨n,rfl⟩
  have step (n : ℕ) (a : Trace M P) : ∃ b : Trace M P,
      b.val ≤ a.val ∧ (Dense (e n) → b.val ∈ e n) := by
    obtain ⟨b,hb,h'⟩ := hm _ (he'' n) a.val a.property
    exact ⟨⟨b,hb⟩,h'⟩
  choose f hf using step
  let a : ℕ → Trace M P := Nat.rec ⟨p₀,hp₀⟩ f
  have ha : Antitone (fun n => (a n).val) := antitone_nat_of_succ_le fun n => (hf n (a n)).1
  let H : Set P := {p | Has M p ∧ ∃ n, (a n).val ≤ p}
  have memH (n) : (a n).val ∈ H := ⟨(a n).property,n,le_rfl⟩
  refine ⟨⟨H,fun _ h' => h'.1,⟨_,memH 0⟩,?_,?_,?_⟩⟩
  · rintro p ⟨_,n,hn⟩ q hq hpq
    exact ⟨hq,n,hn.trans hpq⟩
  · rintro p ⟨_,i,hi⟩ q ⟨_,j,hj⟩
    exact ⟨_,memH (max i j),(ha (le_max_left _ _)).trans hi,(ha (le_max_right _ _)).trans hj⟩
  · intro s hsm hd
    obtain ⟨n,rfl⟩ := (show s ∈ Set.range e from he' ▸ (show s ∈ S from hsm))
    exact ⟨_,memH (n+1),(hf n (a n)).2 hd⟩

structure Presentation (P B : Type u) [Preorder P] [CompleteBooleanAlgebra B] where
  image : P → B
  pos : ∀ p, ⊥ < image p
  mono : Monotone image
  refine : ∀ p b, ⊥ < image p ⊓ b → ∃ q ≤ p, image q ≤ b

abbrev Positive (B : Type u) [CompleteBooleanAlgebra B] := {b : B // ⊥ < b}

def positive (B : Type u) [CompleteBooleanAlgebra B] : Presentation (Positive B) B where
  image := Subtype.val
  pos := Subtype.property
  mono := fun _ _ h => h
  refine := fun p b h => ⟨⟨p.val ⊓ b,h⟩,inf_le_left,inf_le_right⟩

def regular (P : Type u) [Preorder P] : Presentation P (PosetRO P) where
  image := condition
  pos := fun p => lt_of_le_not_ge bot_le fun h => roSet_bot p ((condition_le_iff _ _).mp h)
  mono := fun _ _ h => condition_mono h
  refine := by
    intro p b h
    have ne : (roSet (condition p ⊓ b)).Nonempty := by
      by_contra hn
      exact h.not_ge fun x hx => (hn ⟨x,hx⟩).elim
    obtain ⟨x,hx⟩ := ne
    obtain ⟨hp,hb⟩ := (roSet_inf _ _ _).mp hx
    obtain ⟨q,hqx,hqp⟩ := (lower_mem_double (principalDown P p) x).mp hp x le_rfl
    exact ⟨q,hqp,(condition_mono hqx).trans ((condition_le_iff _ _).mpr hb)⟩

def Projects (e : Presentation P B) (H : FilterOn M P) (G : Generic M B) :=
  ∀ b : B, G.holds b ↔ ∃ p ∈ H.carrier, e.image p ≤ b

theorem decide_join (e : Presentation P B) (s : Set B) :
    Dense {q | e.image q ≤ (sSup s)ᶜ ∨ ∃ b ∈ s, e.image q ≤ b} := by
  intro p
  by_cases h : e.image p ≤ (sSup s)ᶜ
  · exact ⟨p,Or.inl h,le_rfl⟩
  have hex : ∃ b ∈ s, ⊥ < e.image p ⊓ b := by
    by_contra! hn
    apply h
    apply le_compl_iff_disjoint_right.mpr
    rw [sSup_eq_iSup]
    exact disjoint_iSup_iff.mpr fun b => disjoint_iSup_iff.mpr fun hb =>
      disjoint_iff_inf_le.mpr (by by_contra h'; exact hn b hb (lt_of_le_not_ge bot_le h'))
  obtain ⟨b,hb,hpb⟩ := hex
  obtain ⟨q,hq,hle⟩ := e.refine _ _ hpb
  exact ⟨q,Or.inr ⟨_,hb,hle⟩,hq⟩

theorem project (e : Presentation P B) :
    ∀ᶠ M in club, ∀ H : FilterOn M P, ∃ G : Generic M B, Projects e H G := by
  have h : ∀ᶠ M in club, ∀ s : Set B, Has M s →
      Has M {q | e.image q ≤ (sSup s)ᶜ ∨ ∃ b ∈ s, e.image q ≤ b} ∧
      ∀ p : P, Has M p → (∃ b ∈ s, e.image p ≤ b) → ∃ b ∈ s, Has M b ∧ e.image p ≤ b := by
    apply diagonalS
    intro s
    apply (has _).and
    apply diagonalS
    intro p
    by_cases he : ∃ b ∈ s, e.image p ≤ b
    · obtain ⟨b,hb,hb'⟩ := he
      exact (has b).mono fun _ hm _ => ⟨_,hb,hm,hb'⟩
    · exact Eventually.of_forall fun _ h' => (he h').elim
  filter_upwards [h] with M hm H
  let F (b : B) := ∃ p ∈ H.carrier, e.image p ≤ b
  obtain ⟨p,hp⟩ := H.nonempty
  have hmeet {a b} (ha : F a) (hb : F b) : F (a ⊓ b) := by
    obtain ⟨i,hi,h'⟩ := ha
    obtain ⟨j,hj,h''⟩ := hb
    obtain ⟨r,hr,hri,hrj⟩ := H.directed _ hi _ hj
    exact ⟨_,hr,le_inf ((e.mono hri).trans h') ((e.mono hrj).trans h'')⟩
  have bot : ¬ F ⊥ := fun ⟨q,_,h'⟩ => (e.pos q).not_ge h'
  refine ⟨⟨F,⟨p,hp,le_top⟩,bot,fun {_ _} h' ⟨q,hq,hb⟩ =>
    ⟨_,hq,hb.trans h'⟩,@hmeet,?_⟩,fun _ => Iff.rfl⟩
  intro s hs hsup
  obtain ⟨q,hq,h'⟩ := H.meets _ (hm s hs).1 (decide_join e s)
  rcases h' with hneg | hpos
  · have hn := hmeet hsup (show F (sSup s)ᶜ from ⟨q,hq,hneg⟩)
    rw [inf_compl_eq_bot] at hn
    exact (bot hn).elim
  · obtain ⟨b,hb,hbm,hb'⟩ := (hm s hs).2 _ (H.inside _ hq) hpos
    exact ⟨_,hb,hbm,_,hq,hb'⟩

abbrev Add (κ : Cardinal.{u}) := AddPoset ℵ₀ κ

theorem cohen_bit {H : FilterOn M (Add κ)} {G : Generic M (CohenAlgebra κ)}
    (h : Projects (regular (Add κ)) H G) (i : Color κ) (n : Color (ℵ₀ : Cardinal.{u})) :
    In G (checked _ n) (Power.bits (κ := ℵ₀) (fun j => bit ℵ₀ (i,j))) ↔
      ∃ p ∈ H.carrier, ((i,n),true) ∈ p.graph := by
  unfold In
  rw [Power.mem_bits,h]
  exact exists_congr fun p => and_congr_right fun _ => bit_true_iff le_rfl p (i,n)

end IU1794.Extension
end
