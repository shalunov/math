import IU873Diffuse
/-! The precise point at which a same-model instance of the preceding
support theorem is needed. This file proves the specialization from the
three support facts and does not assert the missing producer. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

variable {I a H : M.obj} {b : Real M}

def InternallyFinite (S : M.obj) :=
  ∃ (m : N M) (f : M.obj), Maps M m.v S f ∧
    (∀ r t : N M, r < m → t < m → read M f r.v = read M f t.v → r = t) ∧
    ∀ j, M.mem j S → ∃ r : N M, r < m ∧ read M f r.v = j

def ComputesRow (H : M.obj) (i : N M) (v : M.obj) :=
  ∀ x : Real M, degree x = read M v i.v → Below x (read M H v)
def rowEvent (I H : M.obj) (i : N M) :=
  IU881.cut M (vectors M I) (ComputesRow H i)

theorem row_mem (I H : M.obj) (i : N M) (v : M.obj) :
    M.mem v (rowEvent I H i) ↔ M.mem v (vectors M I) ∧ ComputesRow H i v := by
  apply mem_cut
  apply IU881.allR
  let r := RV.view (V.last (base M))
  let w := (V.root M).up
  exact ((V.degree r).eq (w.rd (V.const i.v))).imp (belowD r ((V.const H).rd w))

theorem row_test (a H : M.obj) (i : N M) (t : M.mem i.v I) :
    M.mem (rowEvent I H i) (coins M I a) ↔
    Fair M (fun z => Below (input a z i) (output I a H z)) := by
  have u : M.sub (rowEvent I H i) (vectors M I) :=
    fun _ h => ((row_mem I H i _).mp h).1
  rw [mem_coins,and_iff_right u]
  apply iff_of_eq
  apply congrArg (Fair M)
  funext z
  rw [row_mem,and_iff_right (vector_in I a z),ComputesRow,input_degree _ _ t]
  apply propext
  exact ⟨fun r => r _ rfl,fun r _ e y v => ((degree_eq _ _).mp e).1.trans (r y v)⟩

/-- No positivity of the cardinal, no matched-parameter assumption, no
factor function, no jump assertion and no comparison with a joint. -/
def SupportFacts (I a H : M.obj) :=
  InternallyFinite (M:=M) (essentials I a H) ∧ Supported I a H ∧
  ∀ i : N M, M.mem i.v (essentials I a H) →
    M.mem (rowEvent I H i) (coins M I a)

def Needed872 (M : Model.{u}) :=
  AD M → ∀ I a, lists M I a → ∀ H b, ImageLaw I a H b → SupportFacts I a H

theorem support_size (ad : AD M) (h : ImageLaw I a H b) (f : SupportFacts I a H) :
    FiniteNonempty (M:=M) (essentials I a H) := by
  obtain ⟨i,d⟩ := nonempty_essential ad h f.2.1
  obtain ⟨m,l,u,t,s⟩ := f.1
  obtain ⟨r,q,_⟩ := s i d
  exact ⟨m,llt (zle r) q,l,u,t,s⟩

theorem support_rows (ad : AD M) (f : SupportFacts (M:=M) I a H) :
    CoveredRows I a H :=
  joint_incidence ad fun i t =>
    (row_test a H i (essentials_sub _ _ _ _ t)).mp (f.2.2 i t)

theorem one_event_of_support (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    (f : SupportFacts I a H) :
    FiniteNonempty (M:=M) (essentials I a H) ∧ M.mem (fullEvent I a H b) (coins M I a) := by
  have s := support_size ad h f
  obtain ⟨l⟩ := (listing_iff _).mp s
  obtain ⟨_,v⟩ := l.restrict_support h f.2.1
  exact ⟨s,supported_event ad d h l (support_rows ad f) v⟩

theorem receiver_873 (M : Model.{u}) : Needed872 M → Printed M :=
  fun prior ad I a d H b h => one_event_of_support ad d h (prior ad I a d H b h)

end IU873
