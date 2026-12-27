import IU13B1Press

/-! The set of closed cuts of cofinality ω₁ exists by first-order Separation. -/
namespace IU13B1.Reflection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {a i x y b S f F : M.obj}

def hits (M : ZFCModel.{u}) (d a : M.obj) : Prop :=
  ∃ f, M.Map f d a ∧ ∀ x, M.mem x a →
    ∃ i y, M.mem i d ∧ M.atPair f i y ∧ (x = y ∨ M.mem x y)

theorem hits_iff {d : M.obj} :
    hits M d a ↔ ∃ f, M.Map f d a ∧ ∀ x, M.mem x a →
      ∃ i, M.mem i d ∧ (x = M.app f i ∨ M.mem x (M.app f i)) := by
  constructor
  · rintro ⟨g,m,t⟩
    refine ⟨g,m,?_⟩
    intro x hx
    obtain ⟨j,y,hj,p,r⟩ := t _ hx
    refine ⟨j,hj,?_⟩
    rw [map_at m p]
    exact r
  · rintro ⟨g,m,t⟩
    refine ⟨g,m,?_⟩
    intro x hx
    obtain ⟨j,hj,p⟩ := t _ hx
    exact ⟨j,_,hj,(m.2 _ hj).2,p⟩

theorem cuts (hb : M.Map b M.omegaTwo M.omegaTwo) :
    ∃ S, Stationary M S ∧ ∀ a, M.mem a S ↔
      M.mem a M.omegaTwo ∧ closedUnder M b a ∧ M.Cofinality M.omegaOne a := by
  obtain ⟨S,h⟩ := M.cut M.omegaTwo (push b (M.env M.omegaOne))
    (fun s => closedUnder M (s 1) (s 0) ∧ hits M (s 2) (s 0) ∧
      ∀ d, M.mem d (s 2) → ¬hits M d (s 0))
    (by unfold closedUnder hits; sets16410)
  change ∀ a, M.mem a S ↔ M.mem a M.omegaTwo ∧ closedUnder M b a ∧
    hits M M.omegaOne a ∧ ∀ d, M.mem d M.omegaOne → ¬hits M d a at h
  have eq (a) : M.mem a S ↔ M.mem a M.omegaTwo ∧
      closedUnder M b a ∧ M.Cofinality M.omegaOne a := by
    rw [h]
    exact ⟨fun p => ⟨p.1,p.2.1,M.laws.omegaOne_spec.1,hits_iff.mp p.2.2.1,
      fun d hd z => p.2.2.2 d hd (hits_iff.mpr z)⟩,
      fun p => ⟨p.1,p.2.1,hits_iff.mpr p.2.2.2.1,
      fun d hd z => p.2.2.2.2 d hd (hits_iff.mp z)⟩⟩
  refine ⟨S,⟨fun _ t => ((h _).mp t).1,?_⟩,eq⟩
  intro C c
  obtain ⟨a,ha,cf,cl⟩ := reflect_at c hb
  exact ⟨a,(eq a).mpr ⟨c.sub _ ha,cl,cf⟩,ha⟩

end IU13B1.Reflection
