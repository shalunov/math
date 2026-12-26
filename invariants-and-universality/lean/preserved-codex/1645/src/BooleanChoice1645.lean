import ReflectionUltra
import Mathlib.Order.Zorn

/-! A finite satisfiability principle over the original complete Boolean algebra.
We prescribe arbitrary lower bounds on events. The extension respects all
finite Boolean operations, even when the algebra of events has more atoms
than the palette. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Set IU1632
universe u
variable {B D J : Type u} [CompleteBooleanAlgebra B]

structure Eval (B D : Type u) [CompleteBooleanAlgebra B] where
  run : Set D → B
  mono : Monotone run
  total : run univ = ⊤
  meet : ∀ A C, run A ⊓ run C ≤ run (A ∩ C)
  neg : ∀ A, (run A)ᶜ = run Aᶜ

namespace Eval

structure Base (S : Set (Set D × B)) : Prop where
  all : (univ, ⊤) ∈ S
  both : ∀ {A C p q}, (A,p) ∈ S → (C,q) ∈ S → (A ∩ C,p ⊓ q) ∈ S
  good : ∀ {A p}, (A,p) ∈ S → A = ∅ → p ≤ ⊥

theorem maximal {S : Set (Set D × B)} (hS : Base S) :
    ∃ T, S ⊆ T ∧ Maximal Base T := by
  apply zorn_subset_nonempty {T | Base T} _ S hS
  intro c hc hd hn
  refine ⟨⋃₀ c, ⟨?_,?_,?_⟩,fun _ ht => subset_sUnion_of_mem ht⟩
  · obtain ⟨T,hT⟩ := hn
    exact mem_sUnion.mpr ⟨T,hT,(hc hT : Base T).all⟩
  · intro A C p q hp hq
    obtain ⟨s,hs,hs'⟩ := mem_sUnion.mp hp
    obtain ⟨t,ht,ht'⟩ := mem_sUnion.mp hq
    obtain ⟨w,hw,h1,h2⟩ := hd.directedOn _ hs _ ht
    exact mem_sUnion.mpr ⟨w,hw,(hc hw : Base w).both (h1 hs') (h2 ht')⟩
  · intro A p hp
    obtain ⟨s,hs,hs'⟩ := mem_sUnion.mp hp
    exact (hc hs : Base s).good hs'

variable {S : Set (Set D × B)} (h : Maximal Base S)
include h

theorem addEvent (A : Set D) (p : B)
    (ok : ∀ C q, (C,q) ∈ S → C ∩ A = ∅ → q ⊓ p ≤ ⊥) : (A,p) ∈ S := by
  let T := {z : Set D × B | ∃ C q, (C,q) ∈ S ∧ (C ⊆ z.1 ∧ z.2 ≤ q ∨
    C ∩ A ⊆ z.1 ∧ z.2 ≤ q ⊓ p)}
  have sub : S ⊆ T := fun z hz => ⟨_,_,hz,.inl ⟨Subset.rfl, le_rfl⟩⟩
  have g : Base T := by
    refine ⟨sub h.1.all,?_,?_⟩
    · rintro X Y x y ⟨C,q,hq,hc⟩ ⟨F,r,hr,hf⟩
      refine ⟨_,_,h.1.both hq hr,?_⟩
      rcases hc with ⟨hc,hx⟩ | ⟨hc,hx⟩ <;> rcases hf with ⟨hf,hy⟩ | ⟨hf,hy⟩
      · exact .inl ⟨inter_subset_inter hc hf, inf_le_inf hx hy⟩
      · exact .inr ⟨fun z hz => ⟨hc hz.1.1,hf ⟨hz.1.2,hz.2⟩⟩,
          le_inf (inf_le_inf hx (hy.trans inf_le_left)) (inf_le_right.trans (hy.trans inf_le_right))⟩
      · exact .inr ⟨fun z hz => ⟨hc ⟨hz.1.1,hz.2⟩,hf hz.1.2⟩,
          le_inf (inf_le_inf (hx.trans inf_le_left) hy) (inf_le_left.trans (hx.trans inf_le_right))⟩
      · exact .inr ⟨fun z hz => ⟨hc ⟨hz.1.1,hz.2⟩,hf ⟨hz.1.2,hz.2⟩⟩,
          le_inf (inf_le_inf (hx.trans inf_le_left) (hy.trans inf_le_left))
            (inf_le_left.trans (hx.trans inf_le_right))⟩
    · rintro X x ⟨C,q,hq,hc⟩ rfl
      rcases hc with ⟨hc,hx⟩|⟨hc,hx⟩
      · exact hx.trans (h.1.good hq (Set.subset_empty_iff.mp hc))
      · exact hx.trans (ok _ _ hq (Set.subset_empty_iff.mp hc))
  exact h.2 g sub ⟨_,_,h.1.all,.inr ⟨inter_subset_right,le_inf le_top le_rfl⟩⟩

omit h in
def score (S : Set (Set D × B)) (A : Set D) : B := ⨆ p : {p | (A,p) ∈ S}, p.val

omit h in
theorem lower {A : Set D} {p : B} (hp : (A,p) ∈ S) : p ≤ score S A :=
  le_iSup (fun p : {p | (A,p) ∈ S} => p.val) ⟨p,hp⟩

theorem attains (A : Set D) : (A,score S A) ∈ S := by
  apply addEvent h
  intro C q hq he
  unfold score
  rw [inf_iSup_eq]
  exact iSup_le fun p => h.1.good (h.1.both hq p.property) he

theorem monoScore {A C : Set D} (e : A ⊆ C) : score S A ≤ score S C := by
  apply lower
  apply addEvent h
  intro F q hq he
  exact h.1.good (h.1.both hq (attains h A))
    (Set.subset_empty_iff.mp ((inter_subset_inter_right _ e).trans he.subset))

theorem negScore (A : Set D) : (score S A)ᶜ = score S Aᶜ := by
  refine le_antisymm (lower (addEvent h _ _ ?_)) (le_compl_iff_disjoint_right.mpr ?_)
  · intro C q hq he
    have hs : C ⊆ A := by
      intro x hx
      by_contra hn
      exact (show x ∈ (∅ : Set D) by rw [← he]; exact ⟨hx,hn⟩).elim
    exact (inf_le_inf (le_trans (lower hq) (monoScore h hs)) le_rfl).trans_eq inf_compl_eq_bot
  · exact disjoint_iff_inf_le.mpr (h.1.good (h.1.both (attains h Aᶜ) (attains h A))
      (compl_inter_self _))

omit h in
theorem extend (f : J → B) (g : J → Set D)
    (ok : ∀ (U : Ultra B) (s : Finset J), (∀ j ∈ s, U.holds (f j)) →
      ∃ d, ∀ j ∈ s, d ∈ g j) : ∃ e : Eval B D, ∀ j, f j ≤ e.run (g j) := by
  classical
  let S := {z : Set D × B | ∃ s : Finset J, (∀ j ∈ s, z.2 ≤ f j) ∧
    ∀ d, (∀ j ∈ s, d ∈ g j) → d ∈ z.1}
  have b : Base S := by
    refine ⟨⟨∅,by simp,fun _ _ => trivial⟩,?_,?_⟩
    · rintro A C p q ⟨s,hs,ha⟩ ⟨t,ht,hc⟩
      refine ⟨s ∪ t,fun j hj => ?_,fun d hd => ⟨ha d (fun j h' => hd j
        (Finset.mem_union_left _ h')),hc d (fun j h' => hd j (Finset.mem_union_right _ h'))⟩⟩
      exact (Finset.mem_union.mp hj).elim (fun h' => inf_le_left.trans (hs j h'))
        (fun h' => inf_le_right.trans (ht j h'))
    · rintro A p ⟨s,hs,ha⟩ rfl
      by_contra hn
      obtain ⟨U,hU⟩ := Ultra.through (bot_lt_iff_ne_bot.mpr (fun e => hn e.le))
      obtain ⟨d,hd⟩ := ok U s fun j hj => U.up (hs j hj) hU
      exact (ha d hd).elim
  obtain ⟨T,sub,m⟩ := maximal b
  exact ⟨⟨score T,fun _ _ => monoScore m,top_unique (lower m.1.all),
    fun A C => lower (m.1.both (attains m A) (attains m C)),negScore m⟩,
      fun j => lower (sub ⟨{j},by simp,by simp⟩)⟩

omit h in
theorem stone (B : Type u) [CompleteBooleanAlgebra B] :
    ∃ e : Eval B (Ultra B), ∀ b, e.run {U | U.holds b} = b := by
  obtain ⟨e,he⟩ := extend (id : B → B) (fun b => {U : Ultra B | U.holds b})
    (fun U _ h' => ⟨U,h'⟩)
  refine ⟨e,fun b => le_antisymm ?_ (he b)⟩
  have g : bᶜ ≤ (e.run {U | U.holds b})ᶜ := by
    rw [e.neg]
    exact le_trans (he bᶜ) (e.mono (fun U hU => (U.neg b).mp hU))
  exact compl_le_compl_iff_le.mp g

end Eval
end IU1645
end
#print axioms IU1645.Eval.extend
#print axioms IU1645.Eval.stone
