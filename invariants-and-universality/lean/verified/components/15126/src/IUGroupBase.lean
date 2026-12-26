module
public import IU156Conjugation
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Finiteness

/-! Structural statements for varieties of groups, §15.12.6. -/

@[expose] public section

namespace IU.Root.Ch17.JointGroups.Boundary

universe u v

def AllRF (E : Set (GroupWord × GroupWord)) : Prop :=
  ∀ (G : Type u) [Group G], GroupModels E G → Group.ResiduallyFinite G

def Identities (F : Type u) [Group F] : Set (GroupWord × GroupWord) :=
  {e | ∀ v : ℕ → F, e.1.eval v = e.2.eval v}

def SylowAbelian (G : Type u) [Group G] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G) (x y : P), x * y = y * x

/-- A single nonidentity element survives in every nontrivial normal subgroup. -/
def GroupSI (G : Type u) [Group G] : Prop :=
  ∃ x : G, x ≠ 1 ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → x ∈ N

def monolith (G : Type u) [Group G] : Subgroup G :=
  sInf {N : Subgroup G | N.Normal ∧ N ≠ ⊥}

variable {G : Type u} [Group G]

instance monolith_normal : (monolith G).Normal where
  conj_mem x hx g := Subgroup.mem_sInf.mpr fun N hN =>
    hN.1.conj_mem x (Subgroup.mem_sInf.mp hx N hN) g

theorem monolith_le (N : Subgroup G) (hn : N.Normal) (hne : N ≠ ⊥) :
    monolith G ≤ N := sInf_le (show N ∈ {K : Subgroup G | K.Normal ∧ K ≠ ⊥} from ⟨hn, hne⟩)

theorem GroupSI.monolith_ne_bot (hs : GroupSI G) : monolith G ≠ ⊥ := by
  obtain ⟨x, hx, h⟩ := hs
  have hm : x ∈ monolith G := Subgroup.mem_sInf.mpr fun N hN => h N hN.1 hN.2
  intro he
  exact hx (Subgroup.mem_bot.mp (he ▸ hm))

variable {E : Set (GroupWord × GroupWord)} {H : Type v} [Group H]

/-- Naturality for a homomorphism between possibly different universes. -/
private theorem eval_map_univ (f : G →* H) (v : ℕ → G) (w : GroupWord) :
    f (w.eval v) = w.eval (f ∘ v) := by
  induction w <;> simp_all only [GroupWord.eval, map_one, map_inv, map_mul, Function.comp_apply]

theorem GroupModels.of_injective (h : GroupModels E G) (f : H →* G)
    (hf : Function.Injective f) : GroupModels E H := by
  intro e he v
  apply hf
  rw [eval_map_univ, eval_map_univ]
  exact h e he _

theorem GroupModels.of_surjective (h : GroupModels E G) (f : G →* H)
    (hf : Function.Surjective f) : GroupModels E H := by
  intro e he v
  choose w hw using fun i => hf (v i)
  have heq : f ∘ w = v := funext hw
  rw [← heq, ← eval_map_univ, ← eval_map_univ, h e he]

theorem GroupModels.pi {ι : Type v} {A : ι → Type u} [∀ i, Group (A i)]
    (h : ∀ i, GroupModels E (A i)) : GroupModels E (∀ i, A i) := by
  intro e he v
  funext i
  let f := Pi.evalMonoidHom A i
  change f _ = f _
  rw [eval_map_univ, eval_map_univ]
  exact h i e he _

end IU.Root.Ch17.JointGroups.Boundary
