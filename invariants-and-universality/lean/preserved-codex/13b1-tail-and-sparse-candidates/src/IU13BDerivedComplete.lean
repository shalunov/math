import IU13BDerivedFiber

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

def Miss (M : ZFCModel.{0}) (X B d f : M.obj) :=
  ∀ x, M.mem x X → M.mem x B → ∃ i, M.mem i X ∧ M.mem i d ∧
    ∀ y, M.mem y X → Emb.Link M X f i y → ¬M.mem x y

theorem miss_formula (M : ZFCModel.{0}) :
    Emb.Adm M (fun X v => Miss M X (v 0) (v 1) (v 2)) := by
  have p := ((Emb.dLink M).imp (Emb.member M 3 5).neg).all 5
  exact ((Emb.member M 3 0).imp (((Emb.member M 4 1).and p).some 4)).all 3

variable (h : Domain M X N j κ) (k : Fiber M κ j z U)
include h k

theorem simultaneous (m : M.mem z (M.app j κ)) (l : M.mem d κ) (u : M.Map f d U) :
    ∃ Y, M.mem Y U ∧ ∀ i, M.mem i d → M.sub Y (M.app f i) := by
  have bound := h.source κ h.point _ l
  have mf : M.mem f X := by
    apply h.maps
    intro t w
    obtain ⟨i,b,rfl⟩ := u.1 t w
    exact ⟨_,_,h.ord.1 _ l _ b,((k _).mp (u.2 _ b).1).1,rfl⟩
  obtain ⟨B,c⟩ := M.cut κ (push d (M.env f))
    (fun s => ∃ i y, M.mem i (s 1) ∧ M.atPair (s 2) i y ∧ ¬M.mem (s 0) y) (by int16410)
  change ∀ x, M.mem x B ↔ M.mem x κ ∧ ∃ i y, M.mem i d ∧ M.atPair f i y ∧ ¬M.mem x y at c
  have sb : M.sub B κ := fun _ b => ((c _).mp b).1
  have miss : Miss M X B d f := by
    intro x _ b
    obtain ⟨_,i,y,r,t,l₀⟩ := (c _).mp b
    have w := h.source _ bound _ r
    refine ⟨i,w,r,?_⟩
    intro v a e
    rw [←map_at u ((Emb.link_iff h.source mf w a).mp e),map_at u t]
    exact l₀
  have fail : Miss M N (M.app j B) (M.app j d) (M.app j f) :=
    (h.elem.transfer3 (miss_formula M) (h.sets _ sb) bound mf).mp miss
  rw [h.fixed _ l] at fail
  have no : ¬M.mem B U := by
    intro b
    obtain ⟨i,ii,id,im⟩ := fail z (h.target _ (h.elem.1.2 _ h.point).1 _ m) ((k _).mp b).2
    have a := h.elem.atPair h.source h.target mf (u.2 _ id).2
    rw [h.fixed _ (h.ord.1 _ l _ id)] at a
    have b' := (h.elem.1.2 _ (h.sets _ ((k _).mp (u.2 _ id).1).1)).1
    exact im _ b' ((Emb.link_iff h.target (h.elem.1.2 _ mf).1 ii b').mpr a)
      ((k _).mp (u.2 _ id).1).2
  obtain ⟨Y,y⟩ := Emb.difference M κ B
  refine ⟨Y,(differences h k m sb y).mpr no,?_⟩
  intro i hi x hx
  obtain ⟨x₀,n⟩ := (y _).mp hx
  exact Classical.byContradiction fun b => n ((c _).mpr ⟨x₀,i,_,hi,(u.2 _ hi).2,b⟩)

theorem ultra (m : M.mem z (M.app j κ)) (out : ¬M.mem z κ) : Ultra M κ U := by
  refine ⟨support h k m out,?_,?_,fun _ _ => simultaneous h k m⟩
  · intro A B r t l
    obtain ⟨s,w⟩ := (k _).mp r
    exact (k _).mpr ⟨l,(h.elem.sub_iff h.source h.target (h.sets _ s) (h.sets _ l)).mpr t _ w⟩
  intro A s
  obtain ⟨B,l⟩ := Emb.difference M κ A
  exact (Classical.em (M.mem A U)).imp_right fun n =>
    ⟨B,(differences h k m s l).mpr n,fun _ b => ((l _).mp b).2⟩

end IU13B1.Derived
