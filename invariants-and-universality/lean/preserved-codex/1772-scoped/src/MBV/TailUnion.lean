import MBV.TailFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

variable {P X : Type u} [Preorder P] {θ r b : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "I" => DeltaCount.Stage θ
local notation "J" => DeltaCount.Stage b

/-- Enumerate the bank on the given stage, filling spare positions by
one constant function. Dense agreement gives a full Boolean cover. -/
theorem function_roster (hb : ℵ₀ ≤ b) (fb : FunctionBank P I J b) :
    ∃ T : J → I → J → B, (∀ j, Functional (T j)) ∧
      ∀ f, Functional f → (⨆ j, ⨅ i, ⨅ y, f i y ⇨ T j i y) = ⊤ := by
  classical
  obtain ⟨M,hM,hfun,hread⟩ := fb
  obtain ⟨e⟩ := (Cardinal.le_def M J).mp (hM.trans_eq (mk_ord_toType _).symm)
  obtain ⟨z⟩ : Nonempty J :=
    mk_ne_zero_iff.mp ((mk_ord_toType _).trans_ne (aleph0_pos.trans_le hb).ne')
  let c (_ : I) (y : J) : B := if y = z then ⊤ else ⊥
  have hc : Functional c := by
    refine ⟨fun i => top_unique (le_iSup_of_le z (by simp [c])),?_⟩
    intro i x y ne
    rcases eq_or_ne x z with rfl|hn
    · simp [c,Ne.symm ne]
    · simp [c,hn]
  let T : J → I → J → B := Function.extend e Subtype.val (fun _ => c)
  have member (m : M) : T (e m) = m.val :=
    e.injective.extend_apply Subtype.val (fun _ => c) m
  refine ⟨T,?_,?_⟩
  · intro j
    by_cases hj : ∃ m, e m = j
    · obtain ⟨m,rfl⟩ := hj
      rw [member]
      exact hfun _ m.property
    · unfold T
      rw [Function.extend_apply' _ _ _ hj]
      exact hc
  · intro f hf
    apply top_unique
    apply le_of_positive_dense
    intro p _
    obtain ⟨q,hq,g,hg,eq⟩ := hread f hf p
    let m : M := ⟨g,hg⟩
    refine ⟨q,hq,(condition_le_iff _ _).mp (le_iSup_of_le (e m) ?_)⟩
    rw [member]
    exact le_iInf fun i => le_iInf fun y => le_himp_iff.mpr ((eq i y).le.trans inf_le_right)

/-- At a limit, combine one inclusion cover per piece. Each table row
selects a menu by a Boolean partition. The pair of piece index and local
slot fits in the original r slots, even for overlapping pieces. -/
theorem bank_of_pieces
    (hi : ℵ₀ ≤ θ) (hr : θ ≤ r) (hb : r ≤ b)
    (fb : FunctionBank P I J b) (S : I → Set X) (cov : ∀ x, ∃ i, x ∈ S i)
    (bank : ∀ i, MenuBank P (S i) r b) : MenuBank P X r b := by
  classical
  let K := DeltaCount.Stage r
  have pairSize : #(I × K) = #K := by
    simp only [mk_prod,Cardinal.lift_id,show #I = θ from mk_ord_toType _,
      show #K = r from mk_ord_toType _,mul_eq_max hi (hi.trans hr),max_eq_right hr]
  obtain ⟨e⟩ := Cardinal.eq.mp pairSize.symm
  obtain ⟨T,hT,full⟩ := function_roster ((hi.trans hr).trans hb) fb
  choose M hm hc using bank
  choose R single exactM using fun i j => hm i j
  let F (i : I) (k : J) (s : K) (x : X) :=
    if h : x ∈ S i then R i k s ⟨x,h⟩ else ⊥
  have unique (i : I) (k : J) (s : K) (x y : X) (ne : x ≠ y) :
      Disjoint (F i k s x) (F i k s y) := by
    unfold F
    split
    · next hx =>
      split
      · next hy =>
        exact single i k s ⟨x,hx⟩ ⟨y,hy⟩ (fun h => ne (congrArg Subtype.val h))
      · exact disjoint_bot_right
    · exact disjoint_bot_left
  let L (j : J) (v : I × K) (x : X) := ⨆ k, T j v.1 k ⊓ F v.1 k v.2 x
  let N (j : J) (x : X) := ⨆ v, L j v x
  refine ⟨N,?_,?_⟩
  · intro j
    refine ⟨fun s => L j (e s),?_,fun x => e.surjective.iSup_comp (fun v => L j v x)⟩
    intro s x y ne
    apply disjoint_iff_inf_le.mpr
    unfold L
    rw [iSup_inf_eq]
    apply iSup_le
    intro k
    rw [inf_iSup_eq]
    apply iSup_le
    intro t
    rcases eq_or_ne k t with rfl|hn
    · exact (inf_le_inf inf_le_right inf_le_right).trans
        (disjoint_iff_inf_le.mp (unique _ _ _ x y ne))
    · exact (inf_le_inf inf_le_left inf_le_left).trans
        (disjoint_iff_inf_le.mp ((hT j).2 _ k t hn))
  · intro D hD
    obtain ⟨list,hs,he⟩ := hD
    have restricted (i : I) : ShortMenu r (fun x : S i => D x.val) := by
      refine ⟨fun s x => list s x.val,?_,fun x => he x.val⟩
      exact fun s x y ne => hs s x.val y.val (fun h => ne (Subtype.ext h))
    choose f total sub one using fun i => arbitrary_cover_partition
      (fun k => ⨅ x : S i, D x.val ⇨ M i k x) (hc i _ (restricted i))
    apply top_unique
    apply (full f ⟨total,one⟩).ge.trans
    apply iSup_mono
    intro j
    let d := ⨅ i, ⨅ k, f i k ⇨ T j i k
    apply le_iInf
    intro x
    apply le_himp_iff.mpr
    obtain ⟨i,hx⟩ := cov x
    change d ⊓ D x ≤ N j x
    have cover : d ⊓ D x = ⨆ k, f i k ⊓ (d ⊓ D x) := by
      rw [← iSup_inf_eq,total,top_inf_eq]
    rw [cover]
    apply iSup_le
    intro k
    have agree : d ⊓ f i k ≤ T j i k :=
      le_himp_iff.mp ((iInf_le _ i).trans (iInf_le _ k))
    have incl : f i k ⊓ D x ≤ M i k ⟨x,hx⟩ :=
      le_himp_iff.mp ((sub i k).trans (iInf_le _ (⟨x,hx⟩ : S i)))
    have step : f i k ⊓ (d ⊓ D x) ≤ T j i k ⊓ M i k ⟨x,hx⟩ :=
      le_inf ((le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans agree)
        ((inf_le_inf le_rfl inf_le_right).trans incl)
    apply step.trans
    rw [← exactM i k ⟨x,hx⟩,inf_iSup_eq]
    apply iSup_le
    intro s
    apply le_iSup_of_le (i,s)
    apply le_iSup_of_le k
    simp only [F,dite_eq_left hx,le_refl]

#print axioms function_roster
#print axioms bank_of_pieces
end MixedBV
end
