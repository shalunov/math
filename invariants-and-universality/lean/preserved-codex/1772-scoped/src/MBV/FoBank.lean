import MBV.FoFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P W : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "S" => DeltaCount.Stage

namespace Wood

/-- Restrict the finite low-degree witness to a smaller Boolean piece
and delete any number of edges there. -/
theorem acyclic_sub {G H : BooleanSimpleGraph B W} {c d : B}
    (ac : Acyclic G d) (cd : c ≤ d) (sub : ∀ x y, c ⊓ H.bit x y ≤ G.bit x y) :
    Acyclic H c := by
  intro T ht
  apply (inf_eq_left.mpr (cd.trans (ac T ht))).ge.trans
  rw [inf_iSup_eq]
  apply iSup_mono
  intro x
  let f := ⨅ y : T, ⨅ z : T, ⨅ _ : y ≠ z, (G.bit x.val y.val ⊓ G.bit x.val z.val)ᶜ
  refine le_iInf fun y => le_iInf fun z => le_iInf fun ne => ?_
  have no : f ≤ (G.bit x.val y.val ⊓ G.bit x.val z.val)ᶜ :=
    ((iInf_le _ y).trans (iInf_le _ z)).trans (iInf_le _ ne)
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  exact (le_inf (inf_le_left.trans (inf_le_right.trans no))
    (le_inf ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
      (sub _ _)) ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)).trans
      (sub _ _)))).trans_eq compl_inf_eq_bot

/-- A forest on d, with all vertices isolated off d, is a forest everywhere. -/
theorem acyclic_mask {G H : BooleanSimpleGraph B W} {d : B}
    (ac : Acyclic G d) (sub : ∀ x y, H.bit x y ≤ d ⊓ G.bit x y) : Acyclic H ⊤ := by
  have onD : Acyclic H d :=
    acyclic_sub ac le_rfl (fun x y => inf_le_right.trans ((sub x y).trans inf_le_right))
  intro T ht
  apply (sup_compl_eq_top (x := d)).ge.trans
  apply sup_le (onD T ht)
  obtain ⟨x,hx⟩ := ht
  apply le_iSup_of_le (⟨x,hx⟩ : T)
  refine le_iInf fun y => le_iInf fun _ => le_iInf fun _ => ?_
  apply le_compl_iff_disjoint_right.mpr
  exact disjoint_iff_inf_le.mpr ((inf_le_inf le_rfl
    (inf_le_left.trans ((sub x y.val).trans inf_le_left))).trans_eq compl_inf_eq_bot)

/-- Count the raw adjacency tables and keep only the Boolean pieces
matching an actual capped forest. Entire tables agree on those pieces,
and the complement has no edges. -/
theorem forest_bank {ρ t : Cardinal.{u}} (hr : ℵ₀ ≤ ρ) (l : Levels ρ) (bank : Bank P ρ t) :
    ∃ J : Type u, #J ≤ t ∧ ∃ H : J → BooleanSimpleGraph B (S ρ),
      (∀ j, Capped l (H j) ∧ Acyclic (H j) ⊤) ∧
      ∀ G, Capped l G → Acyclic G ⊤ → ∀ p : P, ∃ q ≤ p, ∃ j, ∀ x y,
        condition q ⊓ G.bit x y = condition q ⊓ (H j).bit x y := by
  have square : #(S ρ × S ρ) = #(S ρ) := by
    simp only [mk_prod,Cardinal.lift_id,mk_ord_toType,mul_eq_max hr hr,max_self]
  obtain ⟨e⟩ := Cardinal.eq.mp square
  obtain ⟨T,size,cover⟩ := bank
  let F := {G : BooleanSimpleGraph B (S ρ) // Capped l G ∧ Acyclic G ⊤}
  let raw (j : T) (x y : S ρ) := j.val (e (x,y))
  let agrees (j : T) (G : F) := LocalLists.fit ρ ρ
    (fun p : S ρ × S ρ => G.val.bit p.1 p.2) (fun p => raw j p.1 p.2)
  have exactFit (j : T) (G : F) (c : B) : c ≤ agrees j G ↔
      ∀ x y, c ⊓ G.val.bit x y = c ⊓ raw j x y := by
    unfold agrees
    rw [LocalLists.fit_iff]
    constructor
    · rintro ⟨a,b⟩ x y
      exact le_antisymm (le_inf inf_le_left (a (x,y))) (le_inf inf_le_left (b rfl (x,y)))
    · intro h
      exact ⟨fun p => (h p.1 p.2).le.trans inf_le_right,
        fun _ p => (h p.1 p.2).ge.trans inf_le_right⟩
  let mask (j : T) := ⨆ G, agrees j G
  let H (j : T) : BooleanSimpleGraph B (S ρ) :=
    ⟨fun x y => ⨆ G : F, agrees j G ⊓ G.val.bit x y,
      fun x y => iSup_congr fun G => by rw [G.val.symm x y],
      fun x => by simp only [BooleanSimpleGraph.loopless,inf_bot_eq,iSup_bot]⟩
  have table (j : T) (x y : S ρ) : (H j).bit x y = mask j ⊓ raw j x y := by
    unfold mask
    rw [iSup_inf_eq]
    exact iSup_congr fun G => (exactFit j G _).mp le_rfl x y
  have read (j : T) (G : F) (c : B) (h : c ≤ agrees j G) (x y : S ρ) :
      c ⊓ G.val.bit x y = c ⊓ (H j).bit x y := by
    have hm : c ≤ mask j := le_iSup_of_le G h
    rw [table,← inf_assoc,inf_eq_left.mpr hm]
    exact (exactFit j G c).mp h x y
  refine ⟨T,size,H,fun j => ⟨?_,?_⟩,?_⟩
  · apply (capped_iff l (H j)).mpr
    intro x p
    let piece : Option F → B
      | none => (mask j)ᶜ
      | some G => agrees j G
    have all : ⊤ ≤ ⨆ o, piece o := by
      apply (sup_compl_eq_top (x := mask j)).ge.trans
      exact sup_le (iSup_le fun G => le_iSup_of_le (some G) le_rfl) (le_iSup_of_le none le_rfl)
    obtain ⟨q,hq,_|G,cq⟩ := condition_choose (p := p) (le_top.trans all)
    · refine ⟨q,hq,0,aleph0_pos.trans_le hr,fun _ _ => ⊥,fun _ _ _ _ => disjoint_bot_left,?_⟩
      intro y
      rw [table,← inf_assoc]
      have zero : condition q ⊓ mask j = ⊥ :=
        bot_unique ((inf_le_inf cq le_rfl).trans_eq compl_inf_eq_bot)
      rw [zero,bot_inf_eq]
      exact bot_le
    · obtain ⟨r,hq',a,ha,f,hf,hcov⟩ := (capped_iff l G.val).mp G.property.1 x q
      refine ⟨r,hq'.trans hq,a,ha,f,hf,fun y => ?_⟩
      exact (read j G _ ((condition_mono hq').trans cq) x y).ge.trans (hcov y)
  · have ac : Acyclic (H j) (mask j) := by
      intro U hu
      apply iSup_le
      intro G
      exact acyclic_sub G.property.2 le_top (fun x y =>
        (read j G _ le_rfl x y).ge.trans inf_le_right) U hu
    apply acyclic_mask ac
    intro x y
    exact le_inf ((table j x y).le.trans inf_le_left) le_rfl
  · intro G hg ac p
    obtain ⟨q,hq,g,hg',eq⟩ := cover (fun a => G.bit (e.symm a).1 (e.symm a).2) p
    let j : T := ⟨g,hg'⟩
    let D : F := ⟨G,hg,ac⟩
    refine ⟨q,hq,j,read j D _ ((exactFit j D _).mpr ?_)⟩
    intro x y
    have h := eq (e (x,y))
    rw [e.symm_apply_apply] at h
    exact h

#check acyclic_mask
#check forest_bank
#print axioms acyclic_sub
#print axioms acyclic_mask
#print axioms forest_bank
end Wood
end MixedBV
end
