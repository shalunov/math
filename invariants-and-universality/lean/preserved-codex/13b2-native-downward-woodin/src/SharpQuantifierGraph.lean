import SharpEvaluationDomain
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Codes E D F : V.obj}

def sharpAssignmentPush (V : ZFCModel.{0}) (g f x : V.obj) : Prop :=
  V.atPair f V.empty x ∧ ∀ n m y, V.mem n V.omega →
    m = V.succ n → V.atPair g n y → V.atPair f m y

theorem sharp_assignment_push_exists {g x : V.obj}
    (hx : V.mem x U) (hg : V.Map g V.omega U) :
    ∃ f, V.Map f V.omega U ∧ sharpAssignmentPush V g f x := by
  obtain ⟨f,hf,zero,shift⟩ := sharp_internal_push hx hg
  refine ⟨f,hf,zero ▸ (hf.2 _ V.laws.infinity.1.1).2,?_⟩
  rintro n _ y hn rfl hy
  have e := (shift n hn).trans (map_at hg hy)
  exact e ▸ (hf.2 _ (V.laws.infinity.1.2 _ hn)).2

theorem sharp_assignment_push_unique {g f t x : V.obj}
    (hg : V.Map g V.omega U) (hf : V.Map f V.omega U) (ht : V.Map t V.omega U)
    (a : sharpAssignmentPush V g f x) (b : sharpAssignmentPush V g t x) : f = t := by
  have eq (n : V.obj) (hn : V.mem n V.omega) : V.app f n = V.app t n := by
    rcases V.pred n hn with rfl|⟨m,hm,rfl⟩
    · exact (map_at hf a.1).trans (map_at ht b.1).symm
    · exact (map_at hf (a.2 m _ _ hm rfl (hg.2 m hm).2)).trans
        (map_at ht (b.2 m _ _ hm rfl (hg.2 m hm).2)).symm
  apply V.laws.ext
  intro p
  constructor
  · intro hp
    obtain ⟨n,hn,rfl⟩ := hf.1 p hp
    rw [eq n hn]
    exact (ht.2 n hn).2
  · intro hp
    obtain ⟨n,hn,rfl⟩ := ht.1 p hp
    rw [←eq n hn]
    exact (hf.2 n hn).2

/-- Build the actual graph of every possible quantifier-body instance,
including each of the model's elements of U. F reads source syntax of
the quantifier's body. -/
theorem sharp_quantifier_graph (allAssignments : ∀ e, V.mem e E ↔ V.Map e V.omega U)
    (prod : V.Product Codes E D) :
    ∃ H,
      (∀ p q, V.atPair H p q → V.mem p D ∧ V.mem q D) ∧
      (∀ p q, V.mem p D → V.mem q D →
        (V.atPair H p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
          V.atPair F c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x)) ∧
      ∀ c c' e x, V.mem c Codes → V.mem c' Codes → V.mem e E →
        V.mem x U → V.atPair F c c' →
        ∃ t, V.mem t E ∧ sharpAssignmentPush V e t x ∧
          V.atPair H (V.ordered c e) (V.ordered c' t) := by
  obtain ⟨H,hH⟩ := V.relate D D (push F (push U (push V.empty (V.env V.omega))))
    (fun s => ∃ c c' e t x, s 0 = V.ordered c e ∧ s 1 = V.ordered c' t ∧
      V.atPair (s 2) c c' ∧ V.mem x (s 3) ∧ V.atPair t (s 4) x ∧
      ∀ n m y, V.mem n (s 5) → m = V.succ n → V.atPair e n y → V.atPair t m y)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply (ZFCModel.D.orderedEq V 5 4 2).both
      apply (ZFCModel.D.orderedEq V 6 3 1).both
      apply (ZFCModel.D.atPair V 10 4 3).both
      apply (ZFCModel.D.atom V 0 11).both
      apply (ZFCModel.D.atPair V 1 12 0).both
      apply ZFCModel.D.every
      apply ZFCModel.D.every
      apply ZFCModel.D.every
      exact (ZFCModel.D.atom V 2 16).imp ((ZFCModel.D.succEq V 1 2).imp
        ((ZFCModel.D.atPair V 5 2 0).imp (ZFCModel.D.atPair V 4 1 0))))
  change V.Rel D D H (fun p q => ∃ c c' e t x, p = V.ordered c e ∧
    q = V.ordered c' t ∧ V.atPair F c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x) at hH
  have bound (p q : V.obj) (e : V.atPair H p q) : V.mem p D ∧ V.mem q D := by
    obtain ⟨a,b,ha,hb,eq⟩ := hH.1 _ e
    obtain ⟨rp,rq⟩ := ordered_inj (M := V) eq
    exact ⟨rp.symm ▸ ha,rq.symm ▸ hb⟩
  refine ⟨H,bound,hH.2,?_⟩
  intro c c' e x hc hc' he hx hf
  obtain ⟨t,ht,step⟩ := sharp_assignment_push_exists hx ((allAssignments e).mp he)
  have htE := (allAssignments t).mpr ht
  exact ⟨t,htE,step,(hH.2 _ _ ((prod _).mpr ⟨c,e,hc,he,rfl⟩)
    ((prod _).mpr ⟨c',t,hc',htE,rfl⟩)).mpr ⟨c,c',e,t,x,rfl,rfl,hf,hx,step⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
