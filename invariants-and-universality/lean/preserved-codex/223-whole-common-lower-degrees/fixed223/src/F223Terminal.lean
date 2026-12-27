import F223Criterion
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

variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}
open IU223FO.Project

def Breakdown (Y : M.obj) (x : Real M) :=
  isMap M Y ∧ DiffuseLaw Y x ∧ ¬charged Y x (degree x) ∧
  ∃ G C E, Obstruction x 1 G C E ∧ Attached Y x G E ∧ ¬Eventual G 1 ∧ Rich Y x G E ∧
    ∀ (z : Real M) (P : Real M → Prop), Region M P → ¬AE M (fun r => ¬P r) →
      ∃ r s, P r ∧ P s ∧ Project.value Y x r = Project.value Y x s ∧
        ¬TLe r (join (join x z) s) ∧ degree (join x r) ≠ degree (join x s)

theorem breakdown (ad : AD M) (e : (∃ d : N M, CutBound d) ∨ ¬Violations M)
    (f : isMap M Y) (d : DiffuseLaw Y x) (k : ¬charged Y x (degree x)) : Breakdown Y x := by
  obtain ⟨G,C,E,o,a⟩ := anchor ad f d k
  have h : ¬Eventual G 1 := fun u => e.elim
    (fun ⟨_,v⟩ => cut_forbidden ad o u v) (fun z => z (finite_violations ad o u))
  refine ⟨f,d,k,G,C,E,o,a,h,rich_of_unpredicted ad o a h,fun z P g p => ?_⟩
  apply byContradiction
  intro no
  apply p
  have r : Region M (fun u => P u ∧ ¬AllOpen E u) :=
    fun u => (g u).and (allOpenD (RV.const _) u).neg
  apply ((outside_small ad o.small).both (close_escape (P:=fun u => P u ∧ ¬AllOpen E u) ad o h z r)).imp
  intro t b v
  obtain ⟨s,⟨q,w⟩,_,i,m,l⟩ := b.2 ⟨v,b.1⟩ 0
  have u := (a _ _ (good_value o.borel b.1)).1
  have j := (a _ _ (good_value o.borel w)).1
  exact no ⟨t,s,v,q,u.symm.trans ((congrArg degree i).trans j),m,l⟩

/-- The positive branch is the full reader endpoint, including the law
of every raw presentation. Neither alternative on the negative branch
is a claim that such a model or a counterexample exists. -/
theorem fixed_base_alternative (M : Model.{u}) (ad : AD M) :
    ((∀ (Y : M.obj) (x : Real M), isMap M Y → DiffuseLaw Y x → charged Y x (degree x)) ∧
      ∀ I J a H, CountableIn M I → CountableIn M J → IU223FO.Family M I J H →
        ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Least M I J a H S₀ ∧
          Pattern M I J a H S₀ ∧ Intrinsic M I J a H S₀ ∧ Pairs M I J a H S₀ ∧
          (Pairwise M I J a H ↔ Apart M J S₀) ∧
          (Pairwise M I J a H → Samples M I J a H) ∧ IU223FO.Path.IndependentSamples M I J a H) ∨
    (¬FiniteSlices M ∧ ∃ Y x, Hard (M:=M) Y x ∧
      ((Violations M ∧ ∀ d : N M, ¬CutBound d) ∨
        (Breakdown Y x ∧
          ∀ W b, isMap M W → DiffuseLaw W b → ¬charged W b (degree b) → Breakdown W b))) := by
  rcases anchored_alternative M ad with h|⟨t,Y,x,p⟩
  · exact .inl ⟨(fixed_test M ad).mp h,h⟩
  refine .inr ⟨t,Y,x,p,?_⟩
  by_cases j : (∃ d : N M, CutBound d) ∨ ¬Violations M
  · exact .inr ⟨breakdown ad j p.1 p.2.1 p.2.2.1,fun _ _ => breakdown ad j⟩
  exact .inl ⟨byContradiction (fun g => j (.inr g)),fun d g => j (.inl ⟨d,g⟩)⟩

end IU223FO.Fixed
