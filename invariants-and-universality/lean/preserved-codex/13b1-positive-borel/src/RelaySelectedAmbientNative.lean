import RelaySelectedExactArrowNative
import RelaySelectedElementaryImageNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private theorem selected_enlarge {A U V g e : M.obj} (el : Elementary M A U g)
    (incl : Elementary M U V e) (id : ∀ x, M.mem x U → M.app e x = x)
    (sub : M.sub U V) : Elementary M A V g := by
  obtain ⟨k,ke,read⟩ := actual_elementary_composition el incl
  have gm : M.Map g A V := ⟨el.1.1,fun _ xa => ⟨sub _ (el.1.2 _ xa).1,(el.1.2 _ xa).2⟩⟩
  have eq := M.map_ext ke.1 gm fun _ xa => (read _ xa).trans (id _ (el.1.2 _ xa).1)
  exact eq ▸ ke

/-- Keep the full target p(T). The union of the copied charts need not
be transitive, but its inclusion in the transitive target is elementary. -/
theorem actual_selected_ambient_lift
    {δ W η R' p H κ ℓ θ A R Y j I O N D P F L J Q S T C B f D' P' F' L' J' Q' S' U C' B' k f' c : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R')
    (pre : Elementary M (M.app W δ) (M.app R' η) p)
    (ax : M.mem A (M.app W δ)) (a0 : ∃ b, M.mem b A)
    (orig : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (copy : SelectedMapped M (M.app R' η) κ ℓ A p I O N D P F L J Q S T B f
      D' P' F' L' J' Q' S' U C' B' k f' c) :
    (∃ e, Elementary M U (M.app p T) e ∧ ∀ x, M.mem x U → M.app e x = x) ∧
    Elementary M T (M.app p T) k ∧ Elementary M A (M.app p T) c ∧
    Elementary M (M.app p A) U (M.app p f) ∧ Elementary M (M.app p A) (M.app p T) (M.app p f) ∧
    (∀ x, M.mem x A → M.app c x = M.app (M.app p f) (M.app p x)) ∧
    DirectedSeedPresentation M A T (M.app p T) f c ∧
    ∀ Z m c₀, Elementary M (M.app p T) Z m →
      (∀ x, M.mem x A → M.app c₀ x = M.app m (M.app p (M.app f x))) →
      DirectedSeedPresentation M A T Z f c₀ := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tr := v'.trans h'.1.1 (at_top _ _)
  have old := orig.diagrams
  have bd i (ii : M.mem i I) : M.sub (M.app L i) (M.app W δ) := tw _ (old.models.2 _ ii).1
  have bd' i (ii : M.mem i I) : M.sub (M.app L' i) (M.app R' η) :=
    tr _ (copy.diagram.models.2 _ ii).1
  have dr := orig.seeds.coordinates.order
  have base := orig.seeds.coordinates.start
  obtain ⟨r,rr⟩ := M.relate U (M.app p T) (M.env U) (fun q => q 0 = q 1) (by sets16410)
  change M.Rel U (M.app p T) r (fun x y => x = y) at rr
  obtain ⟨e,em,read⟩ := select rr (fun _ xu => ⟨_,copy.sub _ xu,rfl⟩)
  have id x (xu : M.mem x U) := (read _ xu).symm
  have incl : Elementary M U (M.app p T) e := by
    apply actual_directed_commuting_copy_elementary dr copy.diagram.diagram copy.mount
      copy.diagram.models bd' base em
    intro s si
    have oldel := actual_directed_limit_mount_elementary dr old.diagram orig.mount old.models bd si
    have newel := actual_selected_elementary_image h v h' v' pre
      (old.models.2 _ si).1 orig.small oldel
    rw [← copy.models _ si,← copy.charts _ si] at newel
    exact ⟨_,newel,fun _ xx => (id _ ((copy.mount.stage _ si).1.map.2 _ xx).1).symm⟩
  obtain ⟨pf,eq⟩ := actual_selected_exact_arrow h v h' v' pre ax a0 orig copy
  have lift := copy.lift
  have here x (xa : M.mem x A) : M.app c x = M.app e (M.app f' (M.app p x)) := by
    rw [← (lift.square _ xa).2,id _ (lift.incoming.1.2 _ xa).1]
  refine ⟨⟨e,incl,id⟩,selected_enlarge lift.elementary incl id copy.sub,
    selected_enlarge lift.incoming incl id copy.sub,pf,selected_enlarge pf incl id copy.sub,
    eq,lift.compose _ e c incl here,?_⟩
  intro Z m c₀ me ev
  obtain ⟨n,ne,act⟩ := actual_elementary_composition incl me
  apply lift.compose _ n _ ne
  intro x xa
  rw [← (lift.square _ xa).2,act _ (lift.incoming.1.2 _ xa).1,id _ (lift.incoming.1.2 _ xa).1,
    copy.input _ xa,ev _ xa]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
