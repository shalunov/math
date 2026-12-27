import MixedTower1636

/-! θ^Λ=θ for actual names, both before and after the real iteration.
All the Boolean values occurring in an ordinal name can be counted using
its antichain of nonzero pieces. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1645 DeltaCount Order Set
open ShelahActual IU1635 LockedRows EastonBV EastonBV.Name
variable {P : Type} [Preorder P]
local notation "A" => PosetRO P
local notation "T" => Stage theta

def columns (x : Val A theta) : Set T := {i | x.piece i ≠ ⊥}

theorem columns_small (hc : IU1635.CC P lam) (x : Val A theta) :
    #(columns x) ≤ lam := by
  let f := fun i : columns x => x.piece i.val
  have hd {i j : columns x} (ne : i ≠ j) : Disjoint (f i) (f j) :=
    x.apart (fun he => ne (Subtype.ext he))
  have hinj : Function.Injective f := by
    intro i j he
    by_contra ne
    have h := hd ne
    rw [← he,disjoint_self] at h
    exact i.property h
  rw [← mk_range_eq _ hinj]
  apply lt_succ_iff.mp
  apply ro_cc hc
  · rintro ⟨i,hi⟩
    exact i.property hi
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact hd (fun e => ne (congrArg f e))

theorem count_labels (h : Hyp lam theta nu) (hs : #P ≤ theta) (hc : IU1635.CC P lam) :
    #(Val A theta) ≤ theta := by
  let graph (x : Val A theta) : Set (T × A) := {p | p.1 ∈ columns x ∧ x.piece p.1 = p.2}
  have bound (x : Val A theta) : #(graph x) ≤ lam := by
    let f (p : graph x) : columns x := ⟨p.val.1,p.property.1⟩
    have hi : Function.Injective f := by
      intro p q he
      have h₁ : p.val.1 = q.val.1 := congrArg Subtype.val he
      exact Subtype.ext (Prod.ext h₁ (p.property.2.symm.trans
        ((congrArg x.piece h₁).trans q.property.2)))
    exact (mk_le_of_injective hi).trans (columns_small hc x)
  let code (x : Val A theta) : {s : Set (T × A) // #s ≤ lam} := ⟨graph x,bound x⟩
  have le {x y : Val A theta} (he : code x = code y) (i : T) : x.piece i ≤ y.piece i := by
    by_cases h' : x.piece i = ⊥
    · exact h'.trans_le bot_le
    have hy : (i,x.piece i) ∈ graph y :=
      (show graph x = graph y from congrArg Subtype.val he) ▸
        (show (i,x.piece i) ∈ graph x from ⟨h',rfl⟩)
    exact hy.2.ge
  have inj : Function.Injective code := by
    intro x y he
    apply (agree_eq_top_iff _ _).mp
    apply top_unique
    exact x.total.ge.trans (iSup_mono fun i => le_inf le_rfl (le he i))
  exact (mk_le_of_injective inj).trans
    (h.smallSets (prod_bound h.big (mk_ord_toType _).le (ro_size h hs hc)))

def NamedThetaPower (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  (∃ f : T → Labels → Val B theta, Function.Surjective f) ∧
  ∀ μ : Cardinal.{0}, μ < theta → ∀ f : Stage μ → Labels → Val B theta,
    ∃ g : Labels → Val B theta, ∀ i, (⨅ j, (f i j).agree (g j)) = ⊥

theorem named_theta_power (h : Hyp lam theta nu) (hs : #P ≤ theta) (hc : IU1635.CC P lam) :
    NamedThetaPower A := by
  let : Nonempty (Val A theta) := ⟨Test.atom (zeroColor h.big)⟩
  refine ⟨list_of_bound (arrow_bound h label_card.le (count_labels h hs hc)),?_⟩
  intro μ hμ f
  let a := zeroColor h.omega
  have sz : #(Stage μ) ≤ lam := lt_succ_iff.mp
    (((mk_ord_toType μ).trans_lt hμ).trans_eq Mixed.successor.symm)
  have hsm := union_bound h.omega sz (fun i => columns_small hc (f i a))
  obtain ⟨b,hb⟩ := IU1635.fresh (hsm.trans_lt (h.large.trans_eq (mk_ord_toType _).symm))
  refine ⟨fun _ => Test.atom b,fun i => bot_unique ((iInf_le _ a).trans ?_)⟩
  rw [Test.atom_at]
  exact (show (f i a).piece b = ⊥ by
    by_contra hn
    exact hb (mem_iUnion.mpr ⟨i,hn⟩)).le
end IU.Model1636.Steps
