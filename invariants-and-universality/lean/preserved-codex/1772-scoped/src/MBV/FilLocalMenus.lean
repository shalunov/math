import MBV.FilBook

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2400000
noncomputable section
universe u
namespace MixedBV.LocalLists
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P W : Type u} [Preorder P] {ρ k θ b : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "S" => DeltaCount.Stage

variable {X Y : Type u} {a : Cardinal.{u}}

/-- At most one result per slot of the original menu and per tag. -/
theorem tagged (ha : ℵ₀ ≤ a) {D : X → B} (small : ShortMenu a D)
    (U : Y → B) (tag : Y → Bool) (A : X → Y → B)
    (cov : ∀ y, (⨆ x, A x y) = U y) (sub : ∀ x y, A x y ≤ D x)
    (single : ∀ x y z, tag y = tag z → y ≠ z → Disjoint (A x y) (A x z)) :
    ShortMenu a U := by
  obtain ⟨f,hf,ef⟩ := small
  have h : #(S a) = #(S a × Bool) := by
    apply le_antisymm
    · exact Cardinal.mk_le_of_injective (show Function.Injective
        (fun i : S a => (i,false)) from fun _ _ e => congrArg Prod.fst e)
    · rw [mk_prod, mk_bool, Cardinal.lift_two, Cardinal.lift_uzero, mk_ord_toType]
      exact (mul_le_mul' (le_refl a) ((show (2 : Cardinal.{u}) ≤ ℵ₀ from by simp).trans ha)).trans_eq
        ((mul_eq_max ha ha).trans (max_self a))
  obtain ⟨e⟩ := Cardinal.eq.mp h
  let g (it : S a × Bool) (y : Y) :=
    if tag y = it.2 then ⨆ x, f it.1 x ⊓ A x y else ⊥
  refine ⟨fun i => g (e i),?_,?_⟩
  · intro i y z ne
    dsimp only [g]
    split_ifs with hy hz
    · apply disjoint_iff_inf_le.mpr
      rw [iSup_inf_eq]
      apply iSup_le
      intro x
      rw [inf_iSup_eq]
      apply iSup_le
      intro w
      apply disjoint_iff_inf_le.mp
      rcases eq_or_ne x w with rfl|hn
      · exact (single x y z (hy.trans hz.symm) ne).mono inf_le_right inf_le_right
      exact (hf _ _ _ hn).mono inf_le_left inf_le_left
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · intro y
    rw [← cov y, e.surjective.iSup_comp (fun it => g it y)]
    apply le_antisymm
    · apply iSup_le
      intro it
      unfold g
      split
      · exact iSup_mono fun _ => inf_le_right
      exact bot_le
    · apply iSup_le
      intro x
      calc
        A x y = (⨆ i, f i x) ⊓ A x y := by rw [ef,inf_eq_right.mpr (sub x y)]
        _ ≤ _ := by
          rw [iSup_inf_eq]
          apply iSup_le
          intro i
          apply le_iSup_of_le (i,tag y)
          simp only [g,ite_eq_left rfl]
          exact le_iSup_of_le x le_rfl

/-- One common choice of menu preserves the slot bound. -/
theorem mix {M : S b → X → B} (sm : ∀ n, ShortMenu a (M n))
    (f : S b → B) (df : ∀ j l, j ≠ l → Disjoint (f j) (f l)) :
    ShortMenu a (fun t => ⨆ j, f j ⊓ M j t) := by
  choose g hg eg using sm
  refine ⟨fun i t => ⨆ j, f j ⊓ g j i t,?_,?_⟩
  · intro i y z ne
    rw [disjoint_iff_inf_le,iSup_inf_eq]
    apply iSup_le
    intro j
    rw [inf_iSup_eq]
    apply iSup_le
    intro l
    apply disjoint_iff_inf_le.mp
    rcases eq_or_ne j l with rfl|hn
    · exact (hg j i y z ne).mono inf_le_right inf_le_right
    exact (df j l hn).mono inf_le_left inf_le_left
  · intro t
    rw [iSup_comm]
    exact iSup_congr fun j => by rw [← inf_iSup_eq,eg]

def fit (θ a : Cardinal.{u}) (D M : X → B) : B :=
  ⨅ t, (D t ⇨ M t) ⊓ (if a = θ then M t ⇨ D t else ⊤)

theorem fit_iff (D M : X → B) (c : B) :
    c ≤ fit θ a D M ↔
    (∀ t, c ⊓ D t ≤ M t) ∧ (a = θ → ∀ t, c ⊓ M t ≤ D t) := by
  constructor
  · intro h
    refine ⟨fun t => le_himp_iff.mp ((h.trans (iInf_le _ t)).trans inf_le_left),?_⟩
    intro e t
    have h' := (h.trans (iInf_le _ t)).trans inf_le_right
    rw [ite_eq_left e] at h'
    exact le_himp_iff.mp h'
  · rintro ⟨h,h'⟩
    refine le_iInf fun t => le_inf (le_himp_iff.mpr (h t)) ?_
    split
    · exact le_himp_iff.mpr (h' ‹a = θ› t)
    exact le_top

/-- The ambient alphabet is explicit, so that no token outside the two
printed sorts can enter even a menu chosen only for inclusion. -/
structure Catalog (P X : Type u) [Preorder P] (θ a b : Cardinal.{u}) (U : Set X) where
  offer : S b → X → PosetRO P
  small : ∀ j, ShortMenu a (offer j)
  full : ∀ D : X → PosetRO P, ShortMenu a D → (∀ x, x ∉ U → D x = ⊥) →
    (⨆ j, fit θ a D (offer j)) = ⊤

theorem catalog (em : EntryMenus P θ b) (ha : θ ≤ a) (hab : a ≤ b)
    (U : Set X) (size : #U ≤ b) : Nonempty (Catalog P X θ a b U) := by
  have mem := em.1 U size
  have get : ∃ M : S b → U → B, (∀ j, ShortMenu a (M j)) ∧
      ∀ D : U → B, ShortMenu a D → (⨆ j, fit θ a D (M j)) = ⊤ := by
    rcases eq_or_ne a θ with rfl | hn
    · obtain ⟨M,sm,all⟩ := mem.1
      exact ⟨M,sm,fun D hs => by simpa [fit] using all D hs⟩
    · obtain ⟨M,sm,all⟩ := mem.2 a ha hab
      exact ⟨M,sm,fun D hs => by simpa only [fit,ite_eq_right hn,inf_top_eq] using all D hs⟩
  obtain ⟨M,sm,all⟩ := get
  refine ⟨fun j => extendMenu (M j),fun j => short_extend (sm j),?_⟩
  intro D hD supp
  obtain ⟨f,hf,ef⟩ := hD
  have small : ShortMenu a (fun t : U => D t.val) :=
    ⟨fun i t => f i t.val,fun i _ _ h => hf i _ _ (Subtype.val_injective.ne h),fun t => ef t.val⟩
  apply top_unique
  apply (all _ small).ge.trans
  apply iSup_mono
  intro j
  apply le_iInf
  intro x
  by_cases hx : x ∈ U
  · simpa only [fit,extendMenu,dite_eq_left hx] using
      (iInf_le (fun t : U => (D t.val ⇨ M j t) ⊓
        (if a = θ then M j t ⇨ D t.val else ⊤)) ⟨x,hx⟩)
  · simp [extendMenu,hx,supp x hx]

namespace Catalog
variable {U : Set X} (C : Catalog P X θ a b U)

def select (D : X → B) := leastRead (fun j => fit θ a D (C.offer j))

theorem chooses (D : X → B) (j : S b) :
    (∀ t, C.select D j ⊓ D t ≤ C.offer j t) ∧
      (a = θ → ∀ t, C.select D j ⊓ C.offer j t ≤ D t) :=
  (fit_iff _ _ _).mp inf_le_left

/-- Equal requests on a Boolean piece receive the same least label there. -/
theorem consistent {D E : X → B} {c : B} (he : ∀ t, c ⊓ D t = c ⊓ E t) (j : S b) :
    c ⊓ C.select D j = c ⊓ C.select E j := by
  have mov (F G : X → B) (eq : ∀ t, c ⊓ F t = c ⊓ G t) (l : S b) {d : B} (dc : d ≤ c)
      (h : d ≤ fit θ a F (C.offer l)) : d ≤ fit θ a G (C.offer l) := by
    have hd (t : X) : d ⊓ F t = d ⊓ G t := by
      rw [← inf_eq_left.mpr dc,inf_assoc,eq,← inf_assoc,inf_eq_left.mpr dc]
    obtain ⟨f,g⟩ := (fit_iff _ _ _).mp h
    apply (fit_iff _ _ _).mpr
    refine ⟨fun t => (hd t).ge.trans (f t),?_⟩
    intro e t
    exact ((le_inf inf_le_left (g e t)).trans_eq (hd t)).trans inf_le_right
  have step (F G : X → B) (eq : ∀ t, c ⊓ F t = c ⊓ G t) :
      c ⊓ C.select F j ≤ c ⊓ C.select G j := by
    refine le_inf inf_le_left (le_inf (mov F G eq j inf_le_left (inf_le_right.trans inf_le_left)) ?_)
    apply le_compl_iff_disjoint_right.mpr
    rw [disjoint_iff_inf_le,inf_iSup_eq]
    apply iSup_le
    intro l
    have prev := mov G F (fun t => (eq t).symm) l.val
      (inf_le_left.trans (inf_le_left : c ⊓ C.select F j ≤ c)) inf_le_right
    have lower : c ⊓ C.select F j ⊓ fit θ a G (C.offer l.val) ≤
        ⨆ u : Iio j, fit θ a F (C.offer u.val) := le_iSup_of_le l prev
    exact (le_inf lower (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans_eq
      inf_compl_eq_bot
  exact le_antisymm (step D E he) (step E D (fun t => (he t).symm))
end Catalog

#print axioms tagged
#print axioms mix
#print axioms fit
#print axioms fit_iff
#print axioms Catalog
#print axioms catalog
#print axioms Catalog.select
#print axioms Catalog.chooses
#print axioms Catalog.consistent
end MixedBV.LocalLists
end
