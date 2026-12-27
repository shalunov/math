import IU873Upper
/-! Elementary restriction to the essential coordinates. Agreement on
one full internal set suffices. Off the restricted domain a fixed degree
is used, and no representative is selected from a degree. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

variable {I a H D₀ : M.obj} {b : Real M}

def Determines (I a H D₀ : M.obj) :=
  ∀ v w, M.mem v D₀ → M.mem w D₀ →
    (∀ i, M.mem i (essentials I a H) → read M v i = read M w i) →
    read M H v = read M H w

def Supported (I a H : M.obj) :=
  ∃ D₀, M.mem D₀ (coins M I a) ∧ Determines I a H D₀

namespace Listing
variable (l : Listing M (essentials I a H))

theorem equal_subtuple {v w : M.obj} (h : l.restrictVec v = l.restrictVec w)
    (i : M.obj) (u : M.mem i (essentials I a H)) : read M v i = read M w i := by
  obtain ⟨r,t,rfl⟩ := l.onto i u
  rw [← l.restrict_read v t,← l.restrict_read w t,h]

def agreesAt (D₀ v y : M.obj) :=
  ∃ w, M.mem w D₀ ∧ l.restrictVec w = v ∧ read M H w = y

def restrictedValue (D₀ : M.obj) (b : Real M) (v : M.obj) :=
  pick (degree b) (l.agreesAt D₀ v)

theorem restrictedV (D₀ : M.obj) (b : Real M) :
    V (base M) (l.restrictedValue D₀ b) := by
  apply V.pick (r:=l.agreesAt D₀) (V.const _)
  apply D.ex
  let w := V.last (base M).up
  have u : V (base M).up.up (fun z => l.restrictVec z.2) :=
    vgraph (V.const _) (w.up.rd ((V.const l.graph).rd (V.last _)))
  exact (w.mem (V.const _)).and ((u.eq (V.root M).up.up).and
    (((V.const H).rd w).eq (V.last (base M)).up))

theorem restrict_at (v : Determines I a H D₀) (b : Real M) (z : M.obj) (t : M.mem z D₀) :
    l.restrictedValue D₀ b (l.restrictVec z) = read M H z := by
  apply pick_spec (p:=l.agreesAt D₀ (l.restrictVec z)) ⟨z,t,rfl,rfl⟩
  rintro y ⟨w,r,u,rfl⟩
  exact v w z r t (l.equal_subtuple u)

theorem restrict_support (h : ImageLaw I a H b) (d : Supported I a H) :
    ∃ K, l.Factors I a H K := by
  obtain ⟨T,t,v⟩ := d
  obtain ⟨u,r⟩ := (mem_coins _ _ _).mp t
  let f := l.restrictedValue T b
  refine ⟨graphOn M (vectors M l.m.v) f,maps_graph (l.restrictedV T b) ?_,?_⟩
  · intro x _
    by_cases e : ∃ y, l.agreesAt T x y
    · obtain ⟨_,w,c,rfl,_⟩ := e
      unfold f
      rw [l.restrict_at v b _ c]
      exact h.1.2 _ (u _ c)
    unfold f restrictedValue pick
    split
    next q => exact (e (let ⟨w,l,_⟩ := q; ⟨w,l⟩)).elim
    exact in_degrees _
  apply fair_mono r
  intro z w
  have g := (mem_vectors _ _).mpr
    (l.restrict_maps (essentials_sub I a H) (vector_maps I a z))
  rw [rd_graph (l.restrictedV T b) g]
  exact (l.restrict_at v b _ w).symm
end Listing

def RowIncidences (I a H : M.obj) :=
  ∀ i : N M, M.mem i.v (essentials I a H) →
    Fair M (fun z => Below (input a z i) (output I a H z))

theorem joint_incidence (ad : AD M) (e : RowIncidences (M:=M) I a H) :
    CoveredRows I a H := by
  let F := fun i z => M.mem i.v (essentials I a H) ∧ ¬ Below (input a z i) (output I a H z)
  have d : ChoiceDef M F := by
    intro Δ A i x u v
    exact (u.v.mem (V.const _)).and
      (belowD (joinV (RV.view ((V.const a).rd u.v)) (rowV v u))
        ((V.const H).rd (vectorV _ _ v))).neg
  apply (fair_iff _).mpr
  intro k
  apply (thin_sum (k:=k) ad d ?_).sub
  · intro z t
    obtain ⟨i,h⟩ := not_forall.mp t
    exact ⟨i,not_imp.mp h⟩
  intro i
  by_cases l : M.mem i.v (essentials I a H)
  · exact ((fair_iff _).mp (e i l) _).sub fun _ t => t.2
  exact ((fair_iff _).mp (fair_true M) _).sub fun _ t => (l t.1).elim

end IU873
