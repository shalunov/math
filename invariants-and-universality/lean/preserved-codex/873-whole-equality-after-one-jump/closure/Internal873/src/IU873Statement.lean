import IU873Identity
/-! §8.7.3, the literal open head. The test is an internal subset of the
degree-vector carrier. Universally testing every representative does not
require a selector on degrees. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

open IU873.Machine (jump jumpV jump_mono jump_degree)

def FiniteNonempty (S : M.obj) :=
  ∃ m : N M, 0 < m ∧ ∃ f, Maps M m.v S f ∧
    (∀ r t : N M, r < m → t < m → read M f r.v = read M f t.v → r = t) ∧
    ∀ j, M.mem j S → ∃ r : N M, r < m ∧ read M f r.v = j

theorem listing_iff (S : M.obj) : FiniteNonempty (M:=M) S ↔ Nonempty (Listing M S) :=
  ⟨fun ⟨m,p,f,h,u,s⟩ => ⟨⟨m,p,f,h,u,s⟩⟩,
    fun ⟨l⟩ => ⟨l.m,l.positive,l.graph,l.maps,l.injective,l.onto⟩⟩

def IsJoint (b : Real M) (S v : M.obj) (j : Real M) :=
  ∀ t : Real M, TLe j t ↔ TLe b t ∧
    ∀ i : N M, M.mem i.v S → ∀ x : Real M, degree x = read M v i.v → TLe x t

def Three (j y : Real M) :=
  TLe j y ∧ TLe y (jump j) ∧ degree (jump y) = degree (jump j)

def Success (b : Real M) (S H v : M.obj) :=
  ∃ j y : Real M, IsJoint b S v j ∧ degree y = read M H v ∧ Three j y

def fullEvent (I a H : M.obj) (b : Real M) :=
  IU881.cut M (vectors M I) (Success b (essentials I a H) H)

/-- The goal, with finiteness and nonemptiness in the conclusion. -/
def Printed (M : Model.{u}) : Prop :=
  AD M → ∀ I a, lists M I a → ∀ H b, ImageLaw I a H b →
    FiniteNonempty (M:=M) (essentials I a H) ∧ M.mem (fullEvent I a H b) (coins M I a)

theorem isJointD {v : Γ → M.obj} (b : Real M) (S : M.obj) (u : V A v) (d : RV A x) :
    D A fun t => IsJoint b S (v t) (x t) := by
  apply IU881.allR
  let y := RV.view (V.last A)
  apply D.iff (D.TLe d.up y)
  apply D.and (D.TLe (RV.const b) y)
  apply D.allN
  let j := Num.norm (V.last A.up)
  apply D.imp (j.v.mem (V.const S))
  apply IU881.allR
  let z := RV.view (V.last A.up.up)
  exact ((V.degree z).eq (u.up.up.up.rd j.up.v)).imp (D.TLe z y.up.up)

theorem threeD {y : Γ → Real M} (d : RV A x) (e : RV A y) :
    D A fun t => Three (x t) (y t) :=
  (D.TLe d e).and ((D.TLe e (jumpV d)).and
    ((V.degree (jumpV e)).eq (V.degree (jumpV d))))

theorem successD (b : Real M) (S H : M.obj) : D (base M) (Success b S H) := by
  apply D.exR; apply D.exR
  let j := (RV.view (V.last (base M))).up
  let y := RV.view (V.last (base M).up)
  let v := (V.root M).up.up
  exact (isJointD b S v j).and (((V.degree y).eq ((V.const H).rd v)).and (threeD j y))

theorem event_mem (I a H : M.obj) (b : Real M) (v : M.obj) :
    M.mem v (fullEvent I a H b) ↔
      M.mem v (vectors M I) ∧ Success b (essentials I a H) H v :=
  mem_cut _ (successD _ _ _) _

theorem event_fair (I a H : M.obj) (b : Real M) :
    M.mem (fullEvent I a H b) (coins M I a) ↔
    Fair M fun z => Success b (essentials I a H) H (vector M I a z) := by
  have d : M.sub (fullEvent I a H b) (vectors M I) := fun v h =>
    ((event_mem _ _ _ _ v).mp h).1
  rw [mem_coins,and_iff_right d]
  have eq (z) := (event_mem I a H b (vector M I a z)).trans (and_iff_right (vector_in _ _ _))
  exact iff_of_eq (congrArg (Fair M) (funext (fun z => propext (eq z))))

theorem actual_joint {I a H : M.obj} (d : lists M I a)
    (l : Listing M (essentials I a H)) (b z : Real M) :
    IsJoint b (essentials I a H) (vector M I a z) (l.joint a b z) := by
  intro t
  rw [l.joint_lub (essentials_nat d H)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro h
  rw [input_degree a z (essentials_sub I a H _ h)]
  exact ⟨fun p x r => ((degree_eq _ _).mp r).1.trans p,fun p => p _ rfl⟩

theorem joint_same {S v : M.obj} {b j k : Real M} (r : IsJoint b S v j)
    (t : IsJoint b S v k) : degree j = degree k :=
  (degree_eq _ _).mpr ⟨(r _).mpr ((t _).mp (TLe.refl _)),(t _).mpr ((r _).mp (TLe.refl _))⟩

theorem three_respects {j k y z : Real M} (u : degree j = degree k)
    (v : degree y = degree z) (t : Three j y) : Three k z := by
  have p := (degree_eq _ _).mp u
  have q := (degree_eq _ _).mp v
  exact ⟨p.2.trans (t.1.trans q.1),q.2.trans (t.2.1.trans (jump_mono p.1)),
    (jump_degree v).symm.trans (t.2.2.trans (jump_degree u))⟩

theorem success_iff {I a H : M.obj} {b : Real M} (d : lists M I a)
    (h : ImageLaw I a H b) (l : Listing M (essentials I a H)) (z : Real M) :
    Success b (essentials I a H) H (vector M I a z) ↔
      ∀ y, degree y = output I a H z → Three (l.joint a b z) y := by
  constructor
  · rintro ⟨j,y,r,e,t⟩ w q
    exact three_respects (joint_same r (actual_joint d l b z)) (e.trans q.symm) t
  intro t
  obtain ⟨y,e⟩ := (mem_degrees _).mp (output_mem (a:=a) h.1 z)
  exact ⟨_,y,actual_joint d l b z,e.symm,t y e.symm⟩

end IU873
