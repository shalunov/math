import FiniteCodes1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

def dyad (a b : ℕ) : ℝ := a / (2:ℝ)^b

def cost {k : ℕ} (p : Fin k → ℕ × ℕ) : ℝ :=
  ∑ i, ((p i).2 : ℝ)^2 / ((p i).1 : ℝ)^2

def tagPrice (i n s : S.{u}) := pairSet i (pairSet n s)

def sheet (N : Clock O) {k : ℕ} (p : Fin k → ℕ × ℕ) : S.{u} :=
  setSeq k fun i => tagPrice (N.tick i.val) (N.tick (p i).1) (N.tick (p i).2)

abbrev Offer := ℕ × ℕ × (Σ k : ℕ, Fin k → ℕ × ℕ)

def high (p : Offer) : Prop := dyad p.1 p.2.1 ^ 4 ≤ cost p.2.2.2

def quoteTree (p : Offer) : Tree :=
  .pair (.pair (numer p.1) (numer p.2.1)) (.seq p.2.2.1 fun i =>
    .pair (numer i.val) (.pair (numer (p.2.2.2 i).1) (numer (p.2.2.2 i).2)))

def quotes : PSet.{u} :=
  .mk (ULift.{u} {p : Offer // high p}) fun i => (quoteTree i.down.val).ground

def Prices (V : S.{u}) (N : Clock O) (Q : S.{u}) :=
  Q ∈ V ∧ ∀ z, z ∈ Q ↔ ∃ a b k, ∃ p : Fin k → ℕ × ℕ, dyad a b ^ 4 ≤ cost p ∧
    z.Equiv (pairSet (rad N a b) (sheet N p))

theorem quoteOut (N : Clock O) (down : ∀ n ∈ O, Normalize.sub n O)
    (a b k : ℕ) (p : Fin k → ℕ × ℕ) :
    (Tree.out.{u} (quoteTree (a,b,⟨k,p⟩))).Equiv (pairSet (rad N a b) (sheet N p)) := by
  simp only [quoteTree,Tree.out]
  refine pairSet_congr (pairSet_congr (numeral N down a) (numeral N down b)) ?_
  apply PSet.Mem.ext
  intro t
  rw [sheet,seqMem,seqMem]
  refine exists_congr fun i => ?_
  have e := pairSet_congr (numeral N down i.val)
    (pairSet_congr (numeral N down (p i).1) (numeral N down (p i).2))
  exact ⟨fun h => h.trans e,fun h => h.trans e.symm⟩

variable {P : Type u} [Preorder P] {e : Presentation P B} {F : FilterOn M P}

/-- A single ground comparison set for all dyadics and finite price lists.
No input to this set mentions the hosts, support, or chosen table. -/
theorem priceClub (e : Presentation P B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ F : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e F m → ∀ V : S.{u}, V.Equiv (extension F) →
        ∀ N : Clock (segment M ℵ₀), (∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀)) →
          ∃ Q, Prices V N Q := by
  filter_upwards [own quotes.{u},smallEach (fun M p => Correct M B P e κ θ (quoteTree p))
    (fun p => treeClub _ _ _ _),each (fun M (i : ULift.{u} {p : Offer // high p}) =>
      Has M i) (fun _ => has _)] with M h all hits F G m l V same N down
  refine ⟨old M quotes,(PSet.Mem.congr_right same).mpr (PSet.subset_iff.mp
    (l.toChart.base_in l.code) ((base_mem _).mpr ⟨_,h,.refl _⟩)),fun z => ?_⟩
  rw [old_mem]
  constructor
  · rintro ⟨⟨⟨⟨a,b,k,p⟩,cost⟩⟩,_,u⟩
    exact ⟨a,b,k,p,cost,u.trans (((all (a,b,⟨k,p⟩)).2 _ _ _ l).trans (quoteOut N down a b k p))⟩
  rintro ⟨a,b,k,p,cost,u⟩
  exact ⟨⟨⟨(a,b,⟨k,p⟩),cost⟩⟩,hits _,u.trans
    (((all (a,b,⟨k,p⟩)).2 _ _ _ l).trans (quoteOut N down a b k p)).symm⟩

end IU1795.Ordinary.Fourth
end
