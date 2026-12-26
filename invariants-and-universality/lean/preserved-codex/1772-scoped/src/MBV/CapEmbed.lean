import MBV.CappedHost
import MBV.GlobalCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV.Sheets
open Set Cardinal Ordinal Order EastonGround SparseSpectrum
variable {P : Type u} [Preorder P] {r : Cardinal.{u}} {m : Levels r}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r

/-- On the event that b is occupied by y, the neighborhood table at
b is exactly the original bit at y. -/
theorem read_position (pos : V → V → B)
    (inj : ∀ x y a, x ≠ y → Disjoint (pos x a) (pos y a))
    (G : BooleanSimpleGraph B V) (x y b : V) (d : B) (hd : d ≤ pos y b) :
    d ⊓ G.bit x y = d ⊓ (⨆ z, pos z b ⊓ G.bit x z) := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_iSup_of_le y (inf_le_inf hd le_rfl))
  · rw [inf_iSup_eq]
    apply iSup_le
    intro z
    rcases eq_or_ne y z with rfl|h
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · exact ((le_inf (inf_le_left.trans hd) (inf_le_right.trans inf_le_left)).trans
        (disjoint_iff_inf_le.1 (inj _ _ _ h))).trans bot_le

/-- One Boolean choice of position, bound and neighborhood code at
each vertex yields an induced embedding into the fixed capped host. -/
theorem embeds (t : Sheets P m) (e : V ≃ Portals t) (G : BooleanSimpleGraph B V)
    (h : Ranked m G) : ∃ f, MapAt ⊤ G (t.host.relabel e) f := by
  obtain ⟨pos,tag,hpos,hd,inj,ht,htd,far⟩ := h
  let C (x b : V) := ⨆ y, pos y b ⊓ G.bit x y
  choose w hw hdw hr using fun x a => t.dense (m.rank a) (C x)
  let F (x : V) (a : Portals t) := pos x a.1 ⊓ tag x a.2.1 ⊓ w x a.1 a.2.2
  have fp (x : V) (a : Portals t) : F x a ≤ pos x a.1 := inf_le_left.trans inf_le_left
  have ft (x : V) (a : Portals t) : F x a ≤ tag x a.2.1 := inf_le_left.trans inf_le_right
  have fw (x : V) (a : Portals t) : F x a ≤ w x a.1 a.2.2 := inf_le_right
  have unique (x : V) (a b : Portals t) (hn : a ≠ b) : Disjoint (F x a) (F x b) := by
    rcases a with ⟨a,i,c⟩
    rcases b with ⟨b,j,d⟩
    rcases eq_or_ne a b with rfl|ha
    · rcases eq_or_ne i j with rfl|hi
      · have hc : c ≠ d := by rintro rfl; exact hn rfl
        exact (hdw x a c d hc).mono (fw _ _) (fw _ _)
      · exact (htd x i j hi).mono (ft _ _) (ft _ _)
    · exact (hd x a b ha).mono (fp _ _) (fp _ _)
  have deny (x y : V) (a b : Portals t) (hn : ¬ t.permits a b) :
      F x a ⊓ F y b ⊓ G.bit x y = ⊥ := by
    have hz := far x y a.1 b.1 a.2.1 (lt_of_not_ge hn)
    exact bot_unique ((inf_le_inf
      (le_inf (inf_le_inf (fp _ _) (fp _ _)) (inf_le_left.trans (ft _ _))) le_rfl).trans_eq hz)
  have read (x y : V) (a b : Portals t) (hb : m.rank b.1 ≤ m.rank a.1) :
      F x a ⊓ F y b ⊓ G.bit x y = F x a ⊓ F y b ⊓ t.table (m.rank a.1) a.2.2 b.1 := by
    let d := F x a ⊓ F y b
    have he : d ⊓ G.bit x y = d ⊓ C x b.1 :=
      read_position pos inj G x y b.1 d (inf_le_right.trans (fp _ _))
    have he' : d ≤ w x a.1 a.2.2 := inf_le_left.trans (fw _ _)
    refine he.trans ?_
    simpa only [← inf_assoc,inf_eq_left.2 he'] using
      congrArg (d ⊓ ·) (hr x a.1 a.2.2 b.1 hb)
  refine ⟨fun x i => F x (e i),?_,?_,?_,?_⟩
  · intro x
    rw [← hpos x]
    apply iSup_le
    intro a
    have ha : pos x a = ⨆ i, pos x a ⊓ tag x i := by
      rw [← inf_iSup_eq,ht,inf_top_eq]
    apply ha.trans_le
    apply iSup_le
    intro i
    have hw' : pos x a ⊓ tag x i = ⨆ c, pos x a ⊓ tag x i ⊓ w x a c := by
      rw [← inf_iSup_eq,hw,inf_top_eq]
    apply hw'.trans_le
    apply iSup_le
    intro c
    apply le_iSup_of_le (e.symm ⟨a,i,c⟩)
    rw [Equiv.apply_symm_apply]
  · intro x i j hn
    rw [top_inf_eq]
    exact disjoint_iff.1 (unique x _ _ (e.injective.ne hn))
  · intro x y i hn
    rw [top_inf_eq]
    exact disjoint_iff.1 ((inj x y (e i).1 hn).mono (fp _ _) (fp _ _))
  · intro x y i j
    rw [top_inf_eq]
    let a := e i
    let b := e j
    apply t.edge_read a b
    · intro same
      rcases eq_or_ne x y with rfl|hne
      · rw [G.loopless,inf_bot_eq]
      · have he : F y b ≤ pos y a.1 := same.symm ▸ fp y b
        have hdis : Disjoint (F x a) (F y b) := (inj x y a.1 hne).mono (fp _ _) he
        change F x a ⊓ F y b ⊓ G.bit x y = ⊥
        rw [disjoint_iff.1 hdis,bot_inf_eq]
    · exact deny x y a b
    · intro hn
      rw [inf_comm (F x (e i)) (F y (e j)),G.symm x y]
      exact deny y x b a hn
    · exact read x y a b
    · intro hl
      rw [inf_comm (F x (e i)) (F y (e j)),G.symm x y]
      exact read y x b a hl

#print axioms read_position
#print axioms embeds
end MixedBV.Sheets
end
