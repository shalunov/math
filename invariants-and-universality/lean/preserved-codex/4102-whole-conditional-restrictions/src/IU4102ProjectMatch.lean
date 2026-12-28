import IU4102ProjectLabels
import IU4102FreshClass

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable {s : Setting M} {i f p q : M.obj} {R T B : N M → N M → Prop}
variable {mult mult₀ mult₁ local₀ local₁ : Prop}

variable {g p' q' : M.obj}

/-- Abundance and uniqueness on the class numbers themselves. The two
physical parent systems may still be unaligned at this point. -/
structure ProjectMatch (s : Setting M) (i : M.obj) (A : N M → N M → Prop)
    (local₀ local₁ : Prop) : Prop where
  code : ∀ {Γ : Type u} {C : Ctx M Γ} {x y : Γ → N M}, Num C x → Num C y →
    D C (fun t => A (x t) (y t))
  first : ∀ {a b c}, A a c → A b c → a = b
  second : ∀ {a b c}, A a b → A a c → b = c
  common : ∀ k b : N M, ∃ m : N M, b ≤ m ∧ Siblings M.omega s.P.a s.L s.W i k.v m.v ∧ ∃ n, A m n
  all₀ : ¬ local₀ → ∀ m, ∃ n, A m n
  all₁ : ¬ local₁ → ∀ n, ∃ m, A m n
  other₀ : local₀ → ∀ k b : N M, ∃ m : N M, b ≤ m ∧
    Siblings M.omega s.P.a s.L s.W i k.v m.v ∧ ¬ ∃ n, A m n
  other₁ : local₁ → ∀ k b : N M, ∃ n : N M, b ≤ n ∧
    Siblings M.omega s.P.a s.L s.W i k.v n.v ∧ ¬ ∃ m, A m n

theorem ProjectLabels.classNum (g : ProjectLabels s i R mult p f) (r : ProjectClasses s i R mult)
    {a b : N M} (same : R (val M f a) (val M f b)) : a = b :=
  N.ext (IU4103.unique g.labels.labels ((g.projects _ a).mpr (r.refl _)) ((g.projects _ b).mpr same))

theorem ProjectLabels.fresh (g : ProjectLabels s i R mult p f)
    (P Q : N M → Prop)
    (many : ∀ k b : N M, ∃ m : N M, Siblings M.omega s.P.a s.L s.W i k.v m.v ∧
      P m ∧ ∀ l, l < b → ¬ R m l)
    (send : ∀ m n : N M, P m → R m (val M f n) → Q n)
    (k b : N M) : ∃ n : N M, b ≤ n ∧ Siblings M.omega s.P.a s.L s.W i k.v n.v ∧ Q n := by
  obtain ⟨d,dw,bound⟩ := forwardBound s.P.H s.P.hw g.sectionMap b.ok
  obtain ⟨m,sib,pm,new⟩ := many k ⟨d,dw⟩
  let n := val M p m
  have mn := project_val g.labels.labels m
  have same := (g.projects m n).mp mn
  exact ⟨n,(total b n).resolve_right fun lt => new _ (bound _ _ lt (project_val g.sectionMap n)) same,
    sib.trans (g.labels.parent _ _ mn),send _ _ pm same⟩

def Projected (B : N M → N M → Prop) (f g : M.obj) (k l : N M) :=
  B (val M f k) (val M g l)

theorem ProjectPair.matching (data : ProjectPair s i R T B mult₀ mult₁ local₀ local₁)
    (l : ProjectLabels s i R mult₀ p f) (r : ProjectLabels s i T mult₁ p' g) :
    ProjectMatch s i (Projected B f g) local₀ local₁ := by
  have go₀ (m : N M) (x : ∃ n, B m n) : ∃ n, B m (val M g n) := by
    obtain ⟨n,mn⟩ := x
    exact ⟨_,data.receive mn ((r.projects _ _).mp (project_val r.labels.labels n))⟩
  have go₁ (n : N M) (x : ∃ m, B m n) : ∃ m, B (val M f m) n := by
    obtain ⟨m,mn⟩ := x
    exact ⟨_,data.send (data.left.symm ((l.projects _ _).mp (project_val l.labels.labels m))) mn⟩
  refine ⟨fun dx dy => data.code (Num.val (V.const f) dx) (Num.val (V.const g) dy),
    fun h h' => l.classNum data.left (data.first h h'),
    fun h h' => r.classNum data.right (data.second h h'),?_,
    fun no m => go₀ _ (data.all₀ no _),fun no n => go₁ _ (data.all₁ no _),?_,?_⟩
  · refine l.fresh (fun m => ∃ n, B m n) _ ?_ ?_
    · intro k b
      obtain ⟨m,n,sib,mn,new⟩ := data.common k b
      exact ⟨m,sib,⟨n,mn⟩,new⟩
    intro m n pm same
    obtain ⟨b,mb⟩ := go₀ m pm
    exact ⟨b,data.send (data.left.symm same) mb⟩
  · intro yes
    exact l.fresh (fun m => ¬ ∃ n, B m n) _ (data.other₀ yes)
      (fun _ _ no same ⟨_,ab⟩ => no ⟨_,data.send same ab⟩)
  intro yes
  exact r.fresh (fun n => ¬ ∃ m, B m n) _ (data.other₁ yes)
    (fun _ _ no same ⟨_,ab⟩ => no ⟨_,data.receive ab (data.right.symm same)⟩)

theorem ProjectPair.projected_iff (data : ProjectPair s i R T B mult₀ mult₁ local₀ local₁)
    (l : ProjectLabels s i R mult₀ p f) (r : ProjectLabels s i T mult₁ p' g)
    {m n a b : N M} (ma : IU4102.val p m.v a.v) (nb : IU4102.val p' n.v b.v) :
    Projected B f g a b ↔ B m n := by
  have x := (l.projects m a).mp ma
  have y := (r.projects n b).mp nb
  exact ⟨fun eq => data.send x (data.receive eq (data.right.symm y)),
    fun eq => data.send (data.left.symm x) (data.receive eq y)⟩

#print axioms ProjectLabels.fresh
#print axioms ProjectPair.matching
#print axioms ProjectPair.projected_iff

end IU4102PreparedSplit
