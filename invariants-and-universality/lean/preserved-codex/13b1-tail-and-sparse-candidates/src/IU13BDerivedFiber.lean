import IU13BDerivedDomain

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

def Fiber (M : ZFCModel.{0}) (κ j z U : M.obj) :=
  ∀ A, M.mem A U ↔ M.sub A κ ∧ M.mem z (M.app j A)

variable (h : Domain M X N j κ)
include h

theorem fiber (z : M.obj) : ∃ U, Fiber M κ j z U := by
  obtain ⟨U,l⟩ := M.cut (M.power κ) (push j (M.env z))
    (fun s => ∃ Y, M.atPair (s 1) (s 0) Y ∧ M.mem (s 2) Y) (by int16410)
  refine ⟨U,?_⟩
  intro A
  rw [l,M.laws.power_spec]
  apply and_congr_right
  intro a
  exact ⟨fun ⟨_,e,m⟩ => (map_at h.elem.1 e).symm ▸ m,
    fun m => ⟨_,(h.elem.1.2 A (h.sets A a)).2,m⟩⟩

theorem differences (k : Fiber M κ j z U) (m : M.mem z (M.app j κ)) (s : M.sub A κ)
    (l : minus M κ A B) : M.mem B U ↔ ¬M.mem A U := by
  have b := h.sets B (fun _ v => ((l _).mp v).1)
  have t := h.elem.transfer3 (((Emb.member M 3 2).iff
    ((Emb.member M 3 0).and (Emb.member M 3 1).neg)).all 3) h.point (h.sets A s) b
  have z₀ := h.target _ (h.elem.1.2 _ h.point).1 _ m
  have a : M.mem z (M.app j B) ↔ M.mem z (M.app j κ) ∧ ¬M.mem z (M.app j A) :=
    t.mp (fun x _ => l x) z z₀
  rw [k,k,a,and_iff_right s,and_iff_right m,and_iff_right (show M.sub B κ from fun _ v => ((l _).mp v).1)]

theorem support (k : Fiber M κ j z U) (m : M.mem z (M.app j κ))
    (out : ¬M.mem z κ) : Base M κ U := by
  refine ⟨⟨κ,(k _).mpr ⟨fun _ v => v,m⟩⟩,fun _ i => ((k _).mp i).1,?_,?_⟩
  · intro A w x
    obtain ⟨s,t⟩ := (k _).mp w
    have mx := h.sets A s
    have z₀ := h.target _ (h.elem.1.2 _ mx).1 _ t
    apply Classical.byContradiction
    intro no
    have nonempty : ∃ y, M.mem y A := by
      have l := h.elem.transfer3 ((Emb.member M 3 0).some 3) mx mx mx
      obtain ⟨y,_,j⟩ := l.mpr ⟨z,z₀,t⟩
      exact ⟨y,j⟩
    obtain ⟨y,u⟩ := nonempty
    have yx : y = x := Classical.byContradiction fun n => no ⟨y,u,n⟩
    subst x
    have hx := s _ u
    have g := h.elem.transfer3 (((Emb.member M 3 0).imp (Emb.equal M 3 1)).all 3) mx
      (h.source _ h.point _ hx) mx
    have eq : z = M.app j y := g.mp (fun b _ v =>
      Classical.byContradiction fun n => no ⟨b,v,n⟩) z z₀ t
    exact out ((eq.trans (h.fixed _ hx)).symm ▸ hx)
  intro A B a b
  obtain ⟨s,t⟩ := (k _).mp a
  obtain ⟨r,u⟩ := (k _).mp b
  obtain ⟨Y,y⟩ := Emb.intersection M A B
  have sy : M.sub Y κ := fun _ v => s _ ((y _).mp v).1
  have g := h.elem.transfer3 ((((Emb.member M 3 0).and (Emb.member M 3 1)).imp
    (Emb.member M 3 2)).all 3) (h.sets A s) (h.sets B r) (h.sets Y sy)
  have zy : M.mem z (M.app j Y) := g.mp (fun _ _ v => (y _).mpr v) z
    (h.target _ (h.elem.1.2 _ h.point).1 _ m) ⟨t,u⟩
  exact ⟨Y,(k _).mpr ⟨sy,zy⟩,fun _ v => ((y _).mp v).1,fun _ v => ((y _).mp v).2⟩

end IU13B1.Derived
