import PositiveProducts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Bounded by an actual member of the singular aleph. -/
def Below (M : ZFCModel.{0}) (A : M.obj) :=
  ∃ a, M.mem a M.K ∧ M.AtMost A a

variable {A B P f Y : M.obj}

theorem widen (h : M.Map f A X) (s : M.sub X Y) : M.Map f A Y :=
  ⟨h.1,fun _ hx => ⟨s _ (h.2 _ hx).1,(h.2 _ hx).2⟩⟩

theorem map_unique (h : M.Map f A X) {g : M.obj} (j : M.Map g A Y)
    (e : ∀ x, M.mem x A → M.app f x = M.app g x) : f = g := by
  apply M.laws.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := h.1 z hz
    rw [e _ hx]
    exact (j.2 _ hx).2
  · intro hz
    obtain ⟨x,hx,rfl⟩ := j.1 z hz
    rw [← e _ hx]
    exact (h.2 _ hx).2

theorem Below.mono (h : Below M A) (j : M.AtMost B A) : Below M B := by
  obtain ⟨a,ha,b⟩ := h
  exact ⟨a,ha,ZFCModel.trans j b⟩

theorem Below.le (h : Below M A) : M.AtMost A M.K := by
  obtain ⟨a,ha,b⟩ := h
  exact ZFCModel.trans b (sub_bound (M.laws.K_spec.1.1.1.1 _ ha))

theorem Below.pow (h : Below M A) (gch : M.GCH) : Below M (M.power A) := by
  obtain ⟨a,ha,b⟩ := h
  exact Below.mono (small_powers M gch _ ha) (power_mono b)

theorem successor_below (hi : M.mem A M.K) : Below M (M.succ A) := by
  obtain ⟨u,m,inf,_,cof⟩ := M.aleph_cofinal _ _
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
  obtain ⟨i,hi',q⟩ := cof A hi
  refine ⟨_,(m.2 _ hi').1,sub_bound ?_⟩
  intro x hx
  rcases (M.mem_succ _ _).mp hx with h|rfl
  · exact (inf _ hi').1.1.1 _ q _ h
  · exact q

theorem Below.infinite (h : Below M A) :
    ∃ a, M.mem a M.K ∧ M.InfiniteCard a ∧ M.AtMost A a := by
  obtain ⟨a,ha,b⟩ := h
  obtain ⟨u,m,inf,_,cof⟩ := M.aleph_cofinal _ _
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
  obtain ⟨i,hi,q⟩ := cof a ha
  exact ⟨_,(m.2 _ hi).1,inf _ hi,ZFCModel.trans b (sub_bound ((inf _ hi).1.1.1 _ q))⟩

theorem omega_below (M : ZFCModel.{0}) : Below M M.omega := by
  obtain ⟨u,m,inf,_,_⟩ := M.aleph_cofinal _ _
    ⟨M.laws.omegaOne_spec.1,.inr M.laws.omegaOne_spec.2.1⟩ M.laws.K_spec
  exact ⟨_,(m.2 _ M.laws.omegaOne_spec.2.1).1,omega_le (inf _ M.laws.omegaOne_spec.2.1)⟩

theorem Below.prod (u : Below M A) (v : Below M B) (p : M.Product A B P) :
    Below M P := by
  obtain ⟨a,ha,i,s⟩ := u.infinite
  obtain ⟨b,hb,j,t⟩ := v.infinite
  rcases M.laws.K_spec.1.1.1.2.2 _ _ ha hb with rfl|ab|ba
  · exact ⟨_,ha,prod_size i p s t⟩
  · exact ⟨_,hb,prod_size j p (ZFCModel.trans s (sub_bound (j.1.1.1 _ ab))) t⟩
  · exact ⟨_,ha,prod_size i p s (ZFCModel.trans t (sub_bound (i.1.1.1 _ ba)))⟩

theorem Below.space (u : Below M A) (v : Below M B) (gch : M.GCH)
    (p : ∀ f, M.mem f P ↔ M.Map f A B) : Below M P := by
  obtain ⟨C,c⟩ := M.cartesian A B
  apply ((u.prod v c).pow gch).mono
  apply sub_bound
  intro f hf
  have m := (p _).mp hf
  apply (M.laws.power_spec _ _).mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := m.1 _ hz
  exact prod_hit c hx (m.2 _ hx).1

end IU1796.History
