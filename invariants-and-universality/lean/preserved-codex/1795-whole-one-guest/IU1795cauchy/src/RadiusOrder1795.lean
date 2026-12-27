import OrdinaryPrimeSupports1795
import Mathlib.Analysis.Normed.Group.Completion

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
    {p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α)}
open Filter Topology

abbrev Comparison := ℕ × ℕ × ℕ × ℕ
def under (p : Comparison) :=
  0 < p.1 ∧ dyad p.1 p.2.1 < dyad p.2.2.1 p.2.2.2

def pairTree (p : Comparison) : Tree :=
  .pair (.pair (numer p.1) (numer p.2.1)) (.pair (numer p.2.2.1) (numer p.2.2.2))

def comparisons : PSet.{u} :=
  .mk (ULift.{u} {p : Comparison // under p}) fun i => (pairTree i.down.val).ground

def OrderCode (V : S.{u}) (N : Clock O) (Q : S.{u}) :=
  Q ∈ V ∧ ∀ z, z ∈ Q ↔ ∃ a b i j : ℕ, 0 < a ∧ dyad a b < dyad i j ∧
    z.Equiv (pairSet (rad N a b) (rad N i j))

theorem pairOut (N : Clock O) (down : ∀ n ∈ O, Normalize.sub n O)
    (a b i j : ℕ) : (Tree.out.{u} (pairTree (a,b,i,j))).Equiv
      (pairSet (rad N a b) (rad N i j)) := by
  simp only [pairTree,Tree.out]
  exact pairSet_congr (pairSet_congr (numeral N down a) (numeral N down b))
    (pairSet_congr (numeral N down i) (numeral N down j))

variable {Pos : Type u} [Preorder Pos] {e₀ : Presentation Pos B}

theorem radiusClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → ∀ V : S.{u}, V.Equiv (extension F) →
        ∀ N : Clock (segment M ℵ₀), (∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀)) →
          ∃ Q, OrderCode V N Q := by
  filter_upwards [own comparisons.{u},smallEach (fun M p => Correct M B Pos e₀ κ θ (pairTree p))
    (fun p => treeClub _ _ _ _),each (fun M (i : ULift.{u} {p : Comparison // under p}) =>
      Has M i) (fun _ => has _)] with M h all hits F G m l V same N down
  refine ⟨old M comparisons,(PSet.Mem.congr_right same).mpr (PSet.subset_iff.mp
    (l.toChart.base_in l.code) ((base_mem _).mpr ⟨_,h,.refl _⟩)),fun z => ?_⟩
  rw [old_mem]
  constructor
  · rintro ⟨⟨⟨⟨a,b,i,j⟩,cost⟩⟩,_,u⟩
    exact ⟨a,b,i,j,cost.1,cost.2,u.trans (((all (a,b,i,j)).2 _ _ _ l).trans (pairOut N down a b i j))⟩
  rintro ⟨a,b,i,j,hp,lt,u⟩
  exact ⟨⟨⟨(a,b,i,j),hp,lt⟩⟩,hits _,u.trans
    (((all (a,b,i,j)).2 _ _ _ l).trans (pairOut N down a b i j)).symm⟩

theorem radEq {a b i j : ℕ} (u : (rad N a b).Equiv (rad N i j)) :
    a = i ∧ b = j :=
  ⟨tickEq (groundPair_inj u).1,tickEq (groundPair_inj u).2⟩

theorem tiny {ε : ℝ} (h : 0 < ε) : ∃ k, dyad 1 k < ε := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/ε) (show (1:ℝ) < 2 by norm_num)
  exact ⟨k,by rw [dyad,Nat.cast_one,div_lt_iff₀ (by positivity),mul_comm]; exact
    (div_lt_iff₀ h).mp hk⟩

end IU1795.Ordinary.Cauchy
end
