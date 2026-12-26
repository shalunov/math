import CofinalLists1639
import SectionMaps1639

/-! Stabilize the actual words and mix the local receiving groups before
choosing a guest. Local maps may change the representatives on all pieces. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}

def localClass (κ : Cardinal.{u}) (R : ℕ → B) (q : B) (T : Table κ B) : Prop :=
  q ≤ modelTest R T ∧ ∀ A : Table κ B, q ⊓ (modelTest R A ⊓ modelTest (twoCode B) A) ≤
    ⨆ F, arrowTest A T F

theorem mix_stages [Nontrivial B] (R : ℕ → B)
    (h : ∀ p : B, ⊥ < p → ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ T, localClass κ R q T) :
    ∃ T : Table κ B, atStage R T := by
  let I := {i : B × Table κ B // localClass κ R i.1 i.2}
  obtain ⟨q,-,-,T,hT⟩ := h ⊤ bot_lt_top
  let : Nonempty I := ⟨⟨(q,T),hT⟩⟩
  have ht : ⊤ ≤ ⨆ i : I, i.val.1 := by
    by_contra hn
    obtain ⟨u,hu,he,A,hA⟩ := h _ (positive_difference hn)
    have hh : u ≤ ⨆ i : I, i.val.1 := le_iSup_of_le ⟨(u,A),hA⟩ le_rfl
    exact hu.not_ge ((le_inf hh (he.trans inf_le_right)).trans_eq inf_compl_eq_bot)
  obtain ⟨d,hd⟩ := Index.select _ ht
  obtain ⟨L,hl⟩ := Abelian.mix_table d (fun i => i.val.2)
  have below (i : I) : d.piece i ≤ i.val.1 := (le_inf le_top le_rfl).trans (hd i)
  refine ⟨L,top_unique (split_join d.total.ge (fun i r _ hi =>
    ((hl i).model R).le hi ((hi.trans (below i)).trans i.property.1))),fun A => ?_⟩
  refine split_join (le_top.trans d.total.ge) fun i r hr hi => ?_
  have hh := (le_inf (hi.trans (below i)) hr).trans (i.property.2 A)
  exact split_join hh fun F _ hs hf => le_iSup_of_le F (((hl i).target A F).le (hs.trans hi) hf)

structure Bounds (m n : ℕ) (G : Type u) [Group G] : Prop where
  two : ClassTwo G
  powers : ∀ x : G, x ^ m = 1
  derived : ∀ x y : G, ⁅x,y⁆ ^ n = 1

theorem active_bounds {R : ℕ → B} (hs : StablePair q R)
    {G : Type u} [Group G] (hG : Bounds (GroupLaws.m (decided q R))
      (GroupLaws.n (decided q R)) G) : GroupModels (active q R) G := by
  intro e he
  obtain ⟨a,b⟩ := hs _ (bot_lt_iff_ne_bot.mpr he) inf_le_left
  have h : GroupModels (decided (q ⊓ R (equationCode e)) R) G := by
    apply (GroupLaws.pair_iff _ hG.two).mpr
    rw [a,b]
    exact ⟨hG.powers,hG.derived⟩
  exact h e inf_le_right

theorem local_bounds {R : ℕ → B} (hs : StablePair q R)
    (K : Fiber κ B) (hp : ⊥ < K.p) (hq : K.p ≤ q)
    (ha : K.p ≤ modelTest R K.A) (ht : K.p ≤ modelTest (twoCode _) K.A) :
    Bounds (GroupLaws.m (decided q R)) (GroupLaws.n (decided q R)) K.Point := by
  obtain ⟨a,b⟩ := hs K.p hp hq
  have hv := (GroupLaws.pair_iff _ (K.two ht)).mp (K.decided_iff ha)
  rw [a,b] at hv
  exact ⟨K.two ht,hv.1,hv.2⟩

theorem model_roster {R : ℕ → B} {H : Type u} [Group H] (U : Roster κ B H)
    (h : GroupModels (active q R) H) : q ≤ modelTest R U.A := by
  refine U.model (fun e v => ?_)
  by_cases he : q ⊓ R (equationCode e) = ⊥
  · exact he.le.trans bot_le
  rw [h e he v,U.D.refl]
  exact le_top

theorem stage_of_map (hk : ℵ₀ ≤ κ) {R : ℕ → B} (hs : StablePair q R)
    {H : Type u} [Group H] (hH : #H ≤ κ) (D : EqValue B H)
    (hb : Bounds (GroupLaws.m (decided q R)) (GroupLaws.n (decided q R)) H)
    (f : ∀ K : Fiber κ B, ⊥ < K.p → K.p ≤ q →
      Bounds (GroupLaws.m (decided q R)) (GroupLaws.n (decided q R)) K.Point →
      ∃ e, Realizes K.congruence D K.p e) :
    localClass κ R q (Roster.make D hH).A := by
  refine ⟨model_roster _ (active_bounds hs hb),fun A => ?_⟩
  let z := q ⊓ (modelTest R A ⊓ modelTest (twoCode _) A)
  by_cases hz : z = ⊥
  · exact hz.le.trans bot_le
  let K : Fiber κ B := ⟨A,z,inf_le_right.trans (inf_le_left.trans inf_le_left),slot_nonempty hk⟩
  have hp : ⊥ < K.p := bot_lt_iff_ne_bot.mpr hz
  obtain ⟨e,he⟩ := f K hp inf_le_left (local_bounds hs K hp inf_le_left
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
  obtain ⟨F,hF⟩ := Realizes.arrow (K := K) he hH
  exact le_iSup_of_le F hF

end IU1639.NamedGroup.Middle
