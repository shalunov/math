import DifferencePeak1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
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

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

def enumeration : ℚ ≃ ℕ := (Cardinal.eq.mp ((mk_eq_aleph0 ℚ).trans (mk_eq_aleph0 ℕ).symm)).some

def rat (N : Clock O) (a : ℚ) := N.tick (enumeration a)

theorem ratIn (N : Clock O) (a : ℚ) : rat N a ∈ O := N.mem _

theorem ratEq {a b : ℚ} (h : (rat N a).Equiv (rat N b)) : a = b :=
  enumeration.injective (tickEq h)

theorem enumRat {x₀ : S.{u}} (N : Clock O) (h : x₀ ∈ O) : ∃ r, x₀.Equiv (rat N r) := by
  obtain ⟨i,v⟩ := N.enum _ h
  exact ⟨enumeration.symm i,by rwa [rat,Equiv.apply_symm_apply]⟩

variable {Pos : Type u} [Preorder Pos] {α : Type} [Countable α]

def batch (f : α → Tree) : PSet.{u} := .mk (ULift.{u} α) fun i => (f i.down).ground

theorem batchClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) (f : α → Tree) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → ∀ V : S.{u}, V.Equiv (extension F) →
        ∃ r ∈ V, ∀ x, x ∈ r ↔ ∃ i, x.Equiv (Tree.out.{u} (f i)) := by
  filter_upwards [own (batch.{u} f),smallEach (fun M i => Correct M B Pos e₀ κ θ (f i))
    (fun i => treeClub _ _ _ _),each (fun M (i : ULift.{u} α) => Has M i) (fun _ => has _)]
    with M h all hits F G m l V same
  refine ⟨old M (batch f),(PSet.Mem.congr_right same).mpr (PSet.subset_iff.mp
    (l.toChart.base_in l.code) ((base_mem _).mpr ⟨_,h,.refl _⟩)),fun z => ?_⟩
  rw [old_mem]
  exact ⟨fun ⟨i,_,u⟩ => ⟨i.down,u.trans ((all i.down).2 _ _ _ l)⟩,
    fun ⟨i,u⟩ => ⟨⟨i⟩,hits _,u.trans ((all i).2 _ _ _ l).symm⟩⟩

structure RationalOrder (V : S.{u}) (N : Clock O) (Q : S.{u}) : Prop where
  omega : O ∈ V
  graph : Q ∈ V
  read : ∀ (i j : S.{u}) a b, i.Equiv (rat N a) → j.Equiv (rat N b) → (pairSet i j ∈ Q ↔ a < b)

def ratTree (a : ℚ) := numer (enumeration a)

theorem orderClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → ∀ V : S.{u}, V.Equiv (extension F) → segment M ℵ₀ ∈ V →
        ∀ N : Clock (segment M ℵ₀), (∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀)) →
          ∃ Q, RationalOrder V N Q := by
  let f := fun i : {p : ℚ × ℚ // p.1 < p.2} =>
    Tree.pair (ratTree i.val.1) (ratTree i.val.2)
  filter_upwards [batchClub e₀ κ θ f] with M h F G m l V same ho N down
  obtain ⟨Q,hq,u⟩ := h _ _ _ l _ same
  have e (a : ℚ) : (Tree.out.{u} (ratTree a)).Equiv (rat N a) := numeral N down _
  refine ⟨_,ho,hq,fun i j a b x y => ?_⟩
  rw [u]
  constructor
  · rintro ⟨⟨⟨s,t⟩,lt⟩,w⟩
    have w' : (pairSet i j).Equiv (pairSet (Tree.out (ratTree s)) (Tree.out (ratTree t))) := w
    obtain ⟨u,v⟩ := groundPair_inj w'
    rwa [ratEq (x.symm.trans (u.trans (e s))),ratEq (y.symm.trans (v.trans (e t)))]
  intro lt
  exact ⟨⟨(a,b),lt⟩,pairSet_congr (x.trans (e _).symm) (y.trans (e _).symm)⟩

end IU1795.Ordinary.Scalar
end
