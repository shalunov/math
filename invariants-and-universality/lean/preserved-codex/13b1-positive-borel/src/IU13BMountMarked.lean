import IU13BMountCancel
import IU13BMountDescend
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {B φ F' : M.obj}

structure Built (M : ZFCModel.{0}) (P B φ F H X j : M.obj) : Prop where
  skolem : ∃ C U I K, M.Map C U P ∧ Chooses M P C ∧ M.Product M.omega P I ∧
    M.Rel (M.power I) P K (SkOp M P C M.omega) ∧ Shell M P (M.adjoin (M.adjoin B φ) F) K H
  tv : Witnesses M P H
  range : RangeOf M j X H
  elem : Elementary M X P j
  stock : Stage M X
  bounds : Bounds M X
  lists : HasLists M X X
  low : M.sub B X
  fixed : ∀ i, M.mem i B → M.app j i = i
  mark : M.mem φ X ∧ M.app j φ = φ
  chosen : M.mem F H

theorem build_marked (p : Local M P) (b : Bounds M P) (l : HasLists M P P)
    (bt : M.isTrans B) (bw : M.mem M.omega B) (bs : SourceClosed M B)
    (bp : M.sub B P) (fb : M.sub φ B) (fp : M.mem φ P) (f : M.mem F P) :
    ∃ H X j, Built M P B φ F H X j := by
  obtain ⟨C,⟨U,cm⟩,ch⟩ := choose_set M P
  obtain ⟨I,i⟩ := M.cartesian M.omega P
  obtain ⟨K,k⟩ := sk_op_graph M P C I
  obtain ⟨H,h,bh,fh,gh⟩ := marked_shell K bp fp f
  have w := h.witnesses i ch k
  obtain ⟨X,j,tx,e,r⟩ := w.anticollapse h.below p.trans
  have ad : M.sub B (M.adjoin B φ) := fun _ m => (M.adjoin_iff _ _ _).mpr (.inl m)
  obtain ⟨s,a,t,y⟩ := h.collapse_stock l e r tx p b bt bw bs
    (fun _ z => (M.adjoin_iff _ _ _).mpr (.inl (ad _ z)))
  have ta : M.isTrans (M.adjoin B φ) := by
    intro x z v u
    rcases (M.adjoin_iff _ _ _).mp z with c|rfl
    · exact ad _ (bt _ c _ u)
    exact ad _ (fb _ u)
  have cover : M.sub (M.adjoin B φ) H := fun _ m =>
    h.closed.1 _ ((M.adjoin_iff _ _ _).mpr (.inl m))
  obtain ⟨inc,eq⟩ := anticollapse e tx ta (fun _ z => (r _).mp (cover _ z))
  have fa : M.mem φ (M.adjoin B φ) := (M.adjoin_iff _ _ _).mpr (.inr rfl)
  exact ⟨H,X,j,⟨C,U,I,K,cm,ch,i,k,h⟩,w,r,e,s,a,t,fun _ z => inc _ (ad _ z),y,
    ⟨inc _ fa,eq _ fa⟩,gh⟩

theorem Built.preimage (h : Built M P B φ F H X j) (tp : M.isTrans P)
    (bt : M.isTrans B) (ab : M.mem A B) (f : Elementary M A P F) :
    ∃ s, M.mem s X ∧ Elementary M A X s ∧ M.app j s = F ∧
      ∀ i, M.mem i A → M.app j (M.app s i) = M.app F i := by
  obtain ⟨s,sx,eq⟩ := (h.range _).mp h.chosen
  have m : M.Map (M.app j s) (M.app j A) P := by rw [eq,h.fixed _ ab];exact f.1
  obtain ⟨u,d⟩ := descend_map h.elem h.stock.trans tp h.bounds (h.low _ ab) sx m
  have r a (aa : M.mem a A) : M.app j (M.app s a) = M.app F a := by
    rw [d _ aa,eq,h.fixed _ (bt _ ab _ aa)]
  exact ⟨s,sx,cancel_right h.elem f u r,eq,r⟩
end IU13B1.Neeman
