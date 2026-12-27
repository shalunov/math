import SmallScalar1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D E : GroupCode M) {Q R f d b j x y : M.obj}

theorem CutNorm.change (h : CutNorm D Q R f d) (v : NormDistance D d b)
    (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (n : Near M b x y) : M.sub (M.app d x) (M.app d y) := by
  intro z hz
  obtain ⟨r,rfl⟩ := (h.add.1 _).mp ((h.cut D hx).sub _ hz)
  obtain ⟨a,l,e⟩ := (h.cut D hx).round _ hz
  obtain ⟨t,s,k,w⟩ := radius_positive_slack r a l.1 l.2
  have u := h.sum D hx (delta_mem D hx hy) k e ((v _ _ hx hy t).mp (n t))
  unfold difference at u
  rw [← assoc D hx (inverse_mem D hx) hy,
    (show D.prod x (D.inverse x) = D.id from (D.inv_law _ hx).2),
    (show D.prod D.id y = y from (D.unit_law _ hy).1)] at u
  exact (h.cut D hy).upper _ _ w u

theorem CutNorm.congr (h : CutNorm D Q R f d) (v : NormDistance D d b)
    (ab : Abelian D) (hx : M.mem x D.carrier) (hy : M.mem y D.carrier)
    (n : Near M b x y) : M.app d x = M.app d y := by
  exact M.laws.ext _ _ (fun _ => ⟨h.change D v hx hy n _,
    h.change D v hy hx (n.symm D (v.pre D h ab) hx hy) _⟩)

def Definite (Q d : M.obj) :=
  ∀ x, M.mem x D.carrier → M.app d x = Q → x = D.id

theorem quotient_length (h : CutNorm D Q R f d) (v : NormDistance D d b)
    (ab : Abelian D) (s : Separation D E b j) :
    ∃ e, CutNorm E Q R f e ∧ Definite E Q e ∧
      ∀ x, M.mem x D.carrier → M.app e (M.app j x) = M.app d x := by
  have u := s.reps
  obtain ⟨e,m,t⟩ := restrict_graph h.norm u.sub (T := R)
    (fun _ z => (h.norm.2 _ (u.sub _ z)).1)
  have eq (x) (hx : M.mem x D.carrier) : M.app e (M.app j x) = M.app d x :=
    (t _ (u.map.2 _ hx).1).trans ((h.congr D v ab hx (u.val D hx) (u.near _ hx)).symm)
  have onto (x) (hx : M.mem x E.carrier) : ∃ y, M.mem y D.carrier ∧ M.app j y = x :=
    ⟨x,u.sub _ hx,u.fixed _ hx⟩
  refine ⟨e,⟨h.line,h.add,m,?_,?_,?_⟩,?_,eq⟩
  · rw [← s.hom.2.1,eq _ D.unit_mem,h.zero]
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := onto _ hx
    rw [← s.inv _ ha,eq _ (inverse_mem D ha),h.symm _ ha,eq _ ha]
  · intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := onto _ hx
    obtain ⟨c,hc,rfl⟩ := onto _ hy
    rw [← s.hom.2.2 _ _ ha hc,eq _ (product_mem D ha hc),eq _ ha,eq _ hc]
    exact h.triangle _ _ ha hc
  · intro x hx l
    obtain ⟨a,ha,rfl⟩ := onto _ hx
    rw [eq _ ha] at l
    rw [← s.hom.2.1]
    symm
    apply (u.equal _ _ D.unit_mem ha).mpr
    apply (v.near D h D.unit_mem ha).mpr
    unfold difference
    rw [inverse_identity D,(show D.prod D.id a = a from (D.unit_law _ ha).1)]
    exact l

end IU1796.History
