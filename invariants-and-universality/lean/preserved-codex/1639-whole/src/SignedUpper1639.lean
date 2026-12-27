import SignedHost1639

/-! The ℵ₃ list and all local embeddings in the completion of the
actual θ = ℵ₄ signed forcing times Add(ω,ℵ₃). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

variable {P : Type} [Preorder P]

def ListOfHosts (V : ℕ → All P) : Prop :=
  ∃ L : Stage K → Table K (All P), #(Stage K) = ℵ_ 3 ∧
    (∀ i, ∃ k ≥ i, ∃ (W : ℕ → Cut P k) (A : Table K (Cut P k)),
      cutHom P k ∘ W = V ∧ atStage W A ∧ push (cutHom P k) A = L i) ∧
    (∀ i, modelTest V (L i) = ⊤) ∧
    (∀ D : Table K (All P), ∃ j, ∀ i ≥ j,
      modelTest V D ⊓ modelTest (twoCode _) D ≤ ⨆ F, arrowTest D (L i) F) ∧
    (∀ p : All P, p ⊓ failsTwo K V = ⊥ → Covers p K V L)

theorem host_list (h : GCH.{0}) {g : Gates} (a : First g) (V : ℕ → All g.Full) :
    ListOfHosts V := by
  have hc : IU1635.CC (g.Full × Columns) K := count_cc h a.chain _
  obtain ⟨j,hj⟩ := cut_array hc (mk_nat.le.trans second_regular.aleph0_le) V
  let k (i) := max j i
  let e (i) := cutHom g.Full (k i)
  choose W hw using fun i => hj (k i) (le_max_left _ _)
  choose A ha using fun i => stage_host h a (k i) (W i)
  let L (i) := push (e i) (A i)
  have eventual (D : Table K (All g.Full)) :
      ∃ b, ∀ i ≥ b, modelTest V D ⊓ modelTest (twoCode _) D ≤ ⨆ F, arrowTest D (L i) F := by
    obtain ⟨b,hb⟩ := cut_table hc D
    refine ⟨b,fun i hi => ?_⟩
    obtain ⟨X,hX⟩ := hb (k i) (hi.trans (le_max_right _ _))
    have ht : e i ∘ twoCode (Cut g.Full (k i)) = twoCode (All g.Full) :=
      funext fun _ => map_bit _ _
    have he := OrderHomClass.mono (e i) ((ha i).2 X)
    have hV : e i ∘ W i = V := hw i
    change push (e i) X = D at hX
    rw [map_inf,map_model,map_model,hV,hX,ht,map_iSup] at he
    refine he.trans (iSup_le fun F => ?_)
    rw [map_arrow,hX]
    exact le_iSup (arrowTest D (L i)) (fun x y => e i (F x y))
  refine ⟨L,(mk_ord_toType _).trans succ_two,fun i =>
    ⟨k i,le_max_right _ _,W i,A i,hw i,ha i,rfl⟩,fun i => ?_,eventual,fun p ht D => ?_⟩
  · have he := map_model (cutHom g.Full (k i)) (W i) (A i)
    rw [hw,(ha i).1,map_top] at he
    exact he.symm
  obtain ⟨b,hb⟩ := eventual D
  refine le_iSup_of_le b ((le_inf inf_le_right ?_).trans (hb b le_rfl))
  by_contra hn
  apply (positive_difference hn).not_ge
  refine le_trans ?_ ht.le
  exact le_inf (inf_le_left.trans inf_le_left)
    (le_iSup_of_le D (le_inf (inf_le_left.trans inf_le_right) inf_le_right))

theorem ListOfHosts.upper {V : ℕ → All P} (hl : ListOfHosts V)
    {p : All P} (ht : p ⊓ failsTwo K V = ⊥) (t : Bool) :
    Family t p K V (ℵ_ 3) := by
  obtain ⟨L,hs,_,hm,_,hc⟩ := hl
  exact ⟨_,L,hs,fun i => (le_top.trans (hm i).ge).trans inf_le_left,
    fun _ i => le_top.trans (hm i).ge,hc p ht⟩

theorem signed_upper (h : GCH.{0}) :
    ∃ g : Gates, First g ∧ Nontrivial (All g.Full) ∧
    (∀ i : Stage K, Resources (g.Full × Short i) ∧
      ∀ W : ℕ → Cut g.Full i, ∃ T : Table K (Cut g.Full i), atStage W T) ∧
    (∀ V : ℕ → All g.Full, ListOfHosts V) ∧
    ∀ (V : Name (All g.Full)) (t : Bool) (p : All g.Full), p ⊓ failsTwo K (readLaws V) = ⊥ →
      Family t p K (readLaws V) (ℵ_ 3) ∧ ∃ M, p ≤ WcoversGroups t K V (ℵ_ 3) M := by
  obtain ⟨g,a⟩ := signed_first h
  refine ⟨g,a,completion_nontrivial (a.live.some,IU1637Cohen.blank le_rfl),
    fun i => ⟨resources h a i,stage_host h a i⟩,host_list h a,fun V t p ht => ?_⟩
  have hf := (host_list h a (readLaws V)).upper ht t
  refine ⟨hf,?_⟩
  by_cases e : p = ⊥
  · exact ⟨V,e.le.trans bot_le⟩
  exact Wmake second_regular.aleph0_le (bot_lt_iff_ne_bot.mpr e) hf

end IU1639.NamedGroup.Successive
