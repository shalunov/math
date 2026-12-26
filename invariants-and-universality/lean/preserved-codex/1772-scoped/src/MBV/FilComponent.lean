import MBV.TailRead

/-! The component and its ambient neighborhood at a degree cut. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround

variable {P W : Type u} [Preorder P]
local notation "B" => PosetRO P

/-- The part at x is its component inside D. The shell also records
neighbors of that component, including those outside D. -/
structure Shells (G : BooleanSimpleGraph B W) (D : W → B) (r : Cardinal.{u}) where
  part : W → W → B
  shell : W → W → B
  root : ∀ x, D x ≤ part x x
  live : ∀ x y, part x y ≤ D y
  same : ∀ x y z, let c := D x ⊓ D y ⊓ G.bit x y
                  c ⊓ part x z = c ⊓ part y z
  exactShell : ∀ x y, shell x y = part x y ⊔ ⨆ z, part x z ⊓ G.bit z y
  small : ∀ x, ShortMenu r (shell x)

/-- A word is read from right to left. A walk starts in D and may
leave D only on its last step. -/
private def shellWalk {T : Type u} (D : W → B) (step : W → T → W → B) (x : W) :
    List T → W → B := by
  classical
  exact List.rec (fun y => if x = y then D x else ⊥)
    (fun i _ prev y => ⨆ z, prev z ⊓ D z ⊓ step z i y)

/-- Fixing the start and a word leaves at most one endpoint on each piece. -/
private theorem shellWalk_single {T : Type u} (D : W → B) {step : W → T → W → B}
    (hs : ∀ x i y z, y ≠ z → Disjoint (step x i y) (step x i z))
    (x : W) (w : List T) (y z : W) (hne : y ≠ z) :
    Disjoint (shellWalk D step x w y) (shellWalk D step x w z) := by
  classical
  induction w generalizing y z with
  | nil =>
    change Disjoint (if x = y then D x else ⊥) (if x = z then D x else ⊥)
    rcases eq_or_ne x y with rfl | h
    · rw [ite_eq_right hne]
      exact disjoint_bot_right
    · rw [ite_eq_right h]
      exact disjoint_bot_left
  | cons i w ih =>
    change Disjoint (⨆ u, shellWalk D step x w u ⊓ D u ⊓ step u i y)
      (⨆ v, shellWalk D step x w v ⊓ D v ⊓ step v i z)
    apply disjoint_iff_inf_le.mpr
    rw [iSup_inf_eq]
    apply iSup_le
    intro u
    rw [inf_iSup_eq]
    apply iSup_le
    intro v
    apply disjoint_iff_inf_le.mp
    rcases eq_or_ne u v with rfl | h
    · exact (hs u i y z hne).mono inf_le_right inf_le_right
    exact (ih u v h).mono (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_left)

/-- All finite words on r ports fit into r slots. The words ending in D
give the component, and one last unrestricted step includes its neighbors. -/
theorem shells_exist {G : BooleanSimpleGraph B W} {D : W → B} {r : Cardinal.{u}}
    (hr : ℵ₀ ≤ r) (low : ∀ x, D x ≤ upperDegree (G.bit x) (DeltaCount.Stage r)) :
    Nonempty (Shells G D r) := by
  classical
  let T := DeltaCount.Stage r
  let step (z : W) := (ports (G.bit z) T).atSlot
  let reach := shellWalk D step
  let shell (x y : W) := ⨆ w : List T, reach x w y
  let part (x y : W) := shell x y ⊓ D y
  have root (x : W) : D x ≤ part x x := by
    refine le_inf (le_iSup_of_le [] ?_) le_rfl
    change D x ≤ if x = x then D x else ⊥
    rw [ite_eq_left rfl]
  have edge (z : W) (i : T) (y : W) : step z i y ≤ G.bit z y :=
    (le_iSup (fun j => step z j y) i).trans
      (((ports (G.bit z) T).exactList y).le.trans inf_le_right)
  have extend (x z y : W) : part x z ⊓ G.bit z y ≤ shell x y := by
    have covered : part x z ⊓ G.bit z y ≤ ⨆ i, step z i y :=
      (inf_le_inf (inf_le_right.trans (low z)) le_rfl).trans_eq
        ((ports (G.bit z) T).exactList y).symm
    apply (le_inf inf_le_left covered).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro i
    unfold part shell
    rw [iSup_inf_eq,iSup_inf_eq]
    apply iSup_le
    intro w
    apply le_iSup_of_le (i :: w)
    change _ ≤ ⨆ t, reach x w t ⊓ D t ⊓ step t i y
    exact le_iSup_of_le z le_rfl
  have follows (x y : W) {c : B} (hc : c ≤ shell y x) (w : List T) (z : W) :
      c ⊓ reach x w z ≤ shell y z := by
    induction w generalizing z with
    | nil =>
      change c ⊓ (if x = z then D x else ⊥) ≤ _
      rcases eq_or_ne x z with rfl | h
      · exact inf_le_left.trans hc
      rw [ite_eq_right h,inf_bot_eq]
      exact bot_le
    | cons i w ih =>
      change c ⊓ (⨆ t, reach x w t ⊓ D t ⊓ step t i z) ≤ _
      rw [inf_iSup_eq]
      apply iSup_le
      intro t
      rw [← inf_assoc,← inf_assoc]
      exact (inf_le_inf (inf_le_inf (ih t) le_rfl) (edge t i z)).trans (extend y t z)
  have shared (x y z : W) {c : B} (hc : c ≤ shell y x) :
      c ⊓ part x z ≤ c ⊓ part y z := by
    refine le_inf inf_le_left (le_inf ?_ (inf_le_right.trans inf_le_right))
    apply (inf_le_inf le_rfl (show part x z ≤ shell x z from inf_le_left)).trans
    unfold shell
    rw [inf_iSup_eq]
    exact iSup_le fun w => follows x y hc w z
  refine ⟨part,shell,root,fun _ _ => inf_le_right,?_,?_,?_⟩
  · intro x y z
    apply le_antisymm
    · exact shared x y z ((inf_le_inf (inf_le_right.trans (root y)) (G.symm x y).le).trans
        (extend y y x))
    · exact shared y x z ((inf_le_inf (inf_le_left.trans (root x)) le_rfl).trans (extend x x y))
  · intro x y
    refine le_antisymm ?_ (sup_le inf_le_left (iSup_le fun z => extend x z y))
    apply iSup_le
    rintro (_ | ⟨i,w⟩)
    · apply le_trans _ le_sup_left
      change (if x = y then D x else ⊥) ≤ part x y
      rcases eq_or_ne x y with rfl | h
      · rw [ite_eq_left rfl]
        exact root x
      rw [ite_eq_right h]
      exact bot_le
    · apply le_trans _ le_sup_right
      change (⨆ z, reach x w z ⊓ D z ⊓ step z i y) ≤ _
      exact iSup_mono fun z => inf_le_inf
        (inf_le_inf (le_iSup (fun t => reach x t z) w) le_rfl) (edge z i y)
  · intro x
    have ht : #T = r := mk_ord_toType _
    have : Nonempty T := mk_ne_zero_iff.mp (ht.trans_ne (aleph0_pos.trans_le hr).ne')
    have size : #T = #(List T) := by rw [mk_list_eq_max,ht,max_eq_right hr]
    obtain ⟨e⟩ := Cardinal.eq.mp size
    refine ⟨fun i => reach x (e i),?_,fun y => e.surjective.iSup_comp (fun w => reach x w y)⟩
    intro i y z ne
    exact shellWalk_single D (step := step) (fun u => (ports (G.bit u) T).single) x (e i) y z ne

#check shells_exist
#print axioms Shells
#print axioms shellWalk
#print axioms shellWalk_single
#print axioms shells_exist
end MixedBV
end
