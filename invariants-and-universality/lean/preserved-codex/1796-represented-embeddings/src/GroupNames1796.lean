import GraphTruth1796

/-! A group is stored as carrier, unit, product graph and neighborhood
family. Local equality of such packages transports supported Morph graphs.
No agreement of the external operation functions away from the carrier
is used. -/
noncomputable section
namespace IU1796.Groups
open EastonBV EastonBV.Name IU1631 IU1632 FixedCardinal.SectionHost
open FixedCardinal.SectionHost.Ascent
universe u
variable {b : C.{u}} {A D E : WTests.{u}} {F x y z : W.{u}}

def multGraph (D : WTests.{u}) : W.{u} :=
  .sup (D.carrier.idx × D.carrier.idx)
    (fun i => pair (pair (D.carrier.item i.1) (D.carrier.item i.2))
      (D.prod (D.carrier.item i.1) (D.carrier.item i.2)))
    (fun i => D.carrier.weight i.1 ⊓ D.carrier.weight i.2)

def pack (D : WTests.{u}) : W.{u} :=
  pair D.carrier (pair D.unit (pair (multGraph D) (graph D.U)))

theorem graph_mem (D : WTests.{u}) (x y z : W.{u}) :
    mem (pair (pair x y) z) (multGraph D) =
      mem x D.carrier ⊓ mem y D.carrier ⊓ beq z (D.prod x y) := by
  change (⨆ i : D.carrier.idx × D.carrier.idx,
    (D.carrier.weight i.1 ⊓ D.carrier.weight i.2) ⊓
      beq (pair (pair x y) z) (pair (pair (D.carrier.item i.1) (D.carrier.item i.2))
        (D.prod (D.carrier.item i.1) (D.carrier.item i.2)))) = _
  simp only [canonicalPair_beq_eq]
  apply le_antisymm
  · refine iSup_le fun i => le_inf (le_inf
      (le_iSup_of_le i.1 (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans (inf_le_left.trans inf_le_left))))
      (le_iSup_of_le i.2 (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans (inf_le_left.trans inf_le_right))))) ?_
    exact comp (inf_le_right.trans inf_le_right)
      (Ascent.flip ((inf_le_right.trans inf_le_left).trans (D.cong _ _ _ _)))
  · unfold mem
    rw [iSup_inf_eq,iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun j => le_iSup_of_le (i,j) ?_
    have t := fun {p : C.{u}} (g : p ≤ D.carrier.weight i ⊓ beq x (D.carrier.item i))
        (h : p ≤ D.carrier.weight j ⊓ beq y (D.carrier.item j)) (k : p ≤ beq z (D.prod x y)) =>
      le_inf (le_inf (g.trans inf_le_left) (h.trans inf_le_left))
        (le_inf (le_inf (g.trans inf_le_right) (h.trans inf_le_right))
          (comp k ((le_inf (g.trans inf_le_right) (h.trans inf_le_right)).trans
            (D.cong _ _ _ _))))
    exact t (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right

theorem submem (h : b ≤ beq y z) (hx : b ≤ mem x y) : b ≤ mem x z :=
  (le_inf le_rfl hx).trans (mem_congr_set (h.trans ((beq_iff _ _).le.trans inf_le_left)))

theorem pack_eq (e : b ≤ beq (pack D) (pack E)) :
    b ≤ beq D.carrier E.carrier ∧ b ≤ beq D.unit E.unit ∧
    (∀ x y, b ⊓ mem x D.carrier ⊓ mem y D.carrier ≤ beq (D.prod x y) (E.prod x y)) ∧
    ∀ i, b ≤ beq (D.U i) (E.U i) := by
  simp only [pack,canonicalPair_beq_eq,graph_eq,le_inf_iff,le_iInf_iff] at e
  refine ⟨e.1,e.2.1,fun x y => ?_,e.2.2.2⟩
  let p := b ⊓ mem x D.carrier ⊓ mem y D.carrier
  have m : p ≤ mem (pair (pair x y) (D.prod x y)) (multGraph D) := by
    rw [graph_mem]
    exact le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (diag _ _)
  have k := submem (inf_le_left.trans (inf_le_left.trans e.2.2.1)) m
  rw [graph_mem] at k
  exact k.trans inf_le_right

theorem edge_move (e : b ≤ beq D.carrier E.carrier) (q : b ≤ edge A D F x y) :
    b ≤ edge A E F x y :=
  le_inf (le_inf (q.trans (inf_le_left.trans inf_le_left))
    (submem e (q.trans (inf_le_left.trans inf_le_right)))) (q.trans inf_le_right)

theorem transport (e : b ≤ beq (pack D) (pack E)) (m : Morph b A D F) : Morph b A E F := by
  obtain ⟨c,u,p,t⟩ := pack_eq e
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    apply (le_inf inf_le_left (m.total x)).trans
    rw [inf_iSup_eq]
    exact iSup_le fun y => le_iSup_of_le y (edge_move (inf_le_left.trans c) inf_le_right)
  · intro x y z
    have s {d : C.{u}} (h : d ≤ b) (k : d ≤ edge A E F x y) (l : d ≤ edge A E F x z) :
        d ≤ beq y z := (le_inf (le_inf h (edge_move (h.trans (Ascent.flip c)) k))
          (edge_move (h.trans (Ascent.flip c)) l)).trans (m.unique _ _ _)
    exact s (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  · exact (le_inf u (edge_move c m.unit)).trans (move_edge _ _ _ _ _ _)
  · intro x y v w
    have s {d : C.{u}} (h : d ≤ b) (k : d ≤ edge A E F x y) (l : d ≤ edge A E F v w) :
        d ≤ edge A E F (A.prod x v) (E.prod y w) := by
      have a := edge_move (h.trans (Ascent.flip c)) k
      have g := edge_move (h.trans (Ascent.flip c)) l
      have r := (le_inf (le_inf h a) g).trans (m.prod _ _ _ _)
      have eq := (le_inf (le_inf h (a.trans (inf_le_left.trans inf_le_right)))
        (g.trans (inf_le_left.trans inf_le_right))).trans (p y w)
      exact (le_inf eq (edge_move (h.trans c) r)).trans (move_edge _ _ _ _ _ _)
    exact s (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  · intro i
    apply (le_inf le_rfl (m.continuous i)).trans
    rw [inf_iSup_eq]
    refine iSup_mono fun j => le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_
    have step := le_himp_iff.mp
      (show (⨅ x, ⨅ y, (edge A D F x y ⊓ mem x (A.U j)) ⇨ mem y (D.U i)) ≤
        (edge A D F x y ⊓ mem x (A.U j)) ⇨ mem y (D.U i) from
        (iInf_le _ _).trans (iInf_le _ _))
    apply submem (inf_le_left.trans (inf_le_left.trans (t i)))
    exact (le_inf (inf_le_left.trans inf_le_right) (le_inf
      (edge_move (inf_le_left.trans (inf_le_left.trans (Ascent.flip c)))
        (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right))).trans step
  · intro i
    apply (le_inf le_rfl (m.reflects i)).trans
    rw [inf_iSup_eq]
    refine iSup_mono fun j => le_iInf fun x => le_iInf fun y => le_himp_iff.mpr ?_
    have step := le_himp_iff.mp
      (show (⨅ x, ⨅ y, (edge A D F x y ⊓ mem y (D.U j)) ⇨ mem x (A.U i)) ≤
        (edge A D F x y ⊓ mem y (D.U j)) ⇨ mem x (A.U i) from
        (iInf_le _ _).trans (iInf_le _ _))
    exact (le_inf (inf_le_left.trans inf_le_right) (le_inf
      (edge_move (inf_le_left.trans (inf_le_left.trans (Ascent.flip c)))
        (inf_le_right.trans inf_le_left))
      (submem (inf_le_left.trans (inf_le_left.trans (Ascent.flip (t j))))
        (inf_le_right.trans inf_le_right)))).trans step

end IU1796.Groups
