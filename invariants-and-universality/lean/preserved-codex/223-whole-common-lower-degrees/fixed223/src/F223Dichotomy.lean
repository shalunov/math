import F223Cloud
import P223Result
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}

open IU223FO.Project

def Violations (M : Model.{u}) :=
  ∀ n k : N M, 0 < n → S (S 1) ≤ k →
    ∃ (l : N M) (P R : Real M → Prop), Region M P ∧ Local l P ∧
      stretch (size P l) k ≤ pow l ∧ Region M R ∧ Local l R ∧
      (∀ r, R r → Crowded n motion P r) ∧ pow l < stretch (size R l) (S k)

theorem finite_violations (ad : AD M) (o : Obstruction x 1 G C₀ E₀)
    (h : Eventual G 1) : Violations M := by
  intro n k a b
  apply byContradiction
  intro u
  apply majority_defeat ad o h a (signals M) (shifts x _) b
  intro l P R p q d e f z
  exact (total _ _).resolve_right fun r => u ⟨l,P,R,p,q,d,e,f,z,r⟩

def Attached (Y : M.obj) (x : Real M) (G : M.obj) (E : Real M) :=
  ∀ r v, GoodAt G E r v → degree (stripe v 0) = Project.value Y x r ∧
    ¬Cone M x (Project.value Y x r)

def Rich (Y : M.obj) (x : Real M) (G : M.obj) (E : Real M) :=
  ∀ (z : Real M) (P : Real M → Prop) (τ : N M → Real M → N M)
    (D : N M → N M → Real M → N M → N M),
    Region M P → Indices M τ → PredictorD M D →
    let R := Active x E G P τ D
    AE M (fun r => P r → R r ∧ degree (Root G r) = Project.value Y x r ∧
      ¬Cone M x (Project.value Y x r) ∧
      (∀ k, Gain P (Seen G E 1) k r (Root G r)) ∧
      ∀ n, ∃ s, R s ∧ Agree r s n ∧ Root G r = Root G s ∧
        Project.value Y x r = Project.value Y x s ∧
        ¬TLe r (join (join x z) s) ∧ degree (join x r) ≠ degree (join x s))

theorem rich_of_unpredicted (ad : AD M) (o : Obstruction x 1 G C₀ E₀)
    (a : Attached Y x G E₀) (h : ¬Eventual G 1) : Rich Y x G E₀ := by
  intro z P τ D d t v
  apply (joint_escape ad o h z d t v).imp
  intro r u p
  obtain ⟨l,e⟩ := u p
  have w := orbit_self l.2.1
  have g := good_value o.borel w.1
  have q := a _ _ g
  refine ⟨l,q.1,q.2,fun k => w.2.1 k p _ g _ (next _),fun n => ?_⟩
  obtain ⟨s,b,j,i,k,f⟩ := e n
  have c := a _ _ (good_value o.borel (orbit_self b.2.1).1)
  exact ⟨s,b,j,i,q.1.symm.trans ((congrArg degree i).trans c.1),k,f⟩

def Hard (Y : M.obj) (x : Real M) :=
  isMap M Y ∧ DiffuseLaw Y x ∧ ¬charged Y x (degree x) ∧
    ∃ G C E, Obstruction x 1 G C E ∧ Attached Y x G E ∧
      ((Eventual G 1 ∧ Violations M) ∨ (¬Eventual G 1 ∧ Rich Y x G E))

theorem local_failure (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x)
    (k : ¬charged Y x (degree x)) : Hard Y x := by
  obtain ⟨G,C,E,o,a⟩ := anchor ad f d k
  refine ⟨f,d,k,G,C,E,o,a,?_⟩
  by_cases h : Eventual G 1
  · exact .inl ⟨h,finite_violations ad o h⟩
  exact .inr ⟨h,rich_of_unpredicted ad o a h⟩

def AtSite (M : Model.{u}) (I a Y i : M.obj) :=
  M.mem i I ∧ Positive M (extended M I) (changed M I a Y i) ∧
    ¬Project.Hit M I a Y i ∧ Typical M (erase M I i) (fun r =>
      AE M (fun u => Hard (inserted M I a Y i r) (join (row M a i) u)))

theorem site (ad : AD M) (p : Project.Residual M I a Y i) : AtSite M I a Y i :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.imp (fun _ _ u => u.imp
    (fun _ e => local_failure ad e.1 e.2.1 e.2.2.1))⟩

theorem anchored_alternative (M : Model.{u}) (ad : AD M) :
    Whole M ∨ (¬FiniteSlices M ∧ ∃ Y x, Hard (M:=M) Y x) := by
  by_cases b : Whole M
  · exact .inl b
  obtain ⟨Y,x,f,h,t⟩ := (fixed_failure_iff M ad).mp (not_not.mp (mt (whole_iff M ad).mpr b))
  exact .inr ⟨mt (whole_from_finite_slices M ad) b,Y,x,local_failure ad f h t⟩

end IU223FO.Fixed
