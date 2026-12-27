import IU13BLHitTransfer
import IU13BWordUp
import IU13BRankUp

/-! Upward preservation of a witnessed boldface Σ¹₂ statement.
We transfer the rank of the actual tree for this witness. Downward
preservation is only asserted for an already captured witness. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}

def Universal (M : ZFCModel.{0}) (k r x y a : M.obj) :=
  ∀ b, M.Map b M.omega M.omega → Hit M M.omega k r x y a b

def Possible (M : ZFCModel.{0}) (k r x y : M.obj) :=
  ∃ a, M.Map a M.omega M.omega ∧ Universal M k r x y a

theorem universal_image (N : Numbering M k) :
    Universal E (e.j k) (e.j r) (e.j x) (e.j y) (e.j a) ↔ Universal M k r x y a := by
  constructor
  · exact fun h b t => (hit_image e N).mp (h _ (omega_map_image e t))
  intro h b t
  obtain ⟨F,w,d,m,inj,_⟩ := number_words M
  obtain ⟨W,wf⟩ := tree_set M F d
  obtain ⟨z,tree⟩ := bad_tree m k r x y a
  have hx := (bad_wf_iff w m inj wf tree).mpr h
  have ww := words_image e w
  have no := Rank.Height.no_new_branch e w m inj wf hx ww
  have md := map_image e m
  rw [e.natural] at md
  exact Classical.byContradiction fun fail => no
    ((bad_branch_iff ww md (inj_image e m inj) (tree_image e N tree)).mpr ⟨b,t,fail⟩)

theorem possible_up (N : Numbering M k) (h : Possible M k r x y) :
    Possible E (e.j k) (e.j r) (e.j x) (e.j y) := by
  obtain ⟨a,m,u⟩ := h
  exact ⟨_,omega_map_image e m,(universal_image e N).mpr u⟩

end IU13B.ModelBT.Wadge.Projective
