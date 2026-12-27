import OrdinaryBankObstruction1795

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

/-- Ground finite sets in the language of pairs and finite families. -/
inductive Tree : Type where
  | pair (a b : Tree)
  | seq (k : ℕ) (f : Fin k → Tree)

def Tree.ground : Tree → PSet.{u}
  | .pair a b => groundPair a.ground b.ground
  | .seq k f => .mk (Digit.{u} k) fun i => (f i.down).ground

def setSeq (k : ℕ) (f : Fin k → S.{u}) : S.{u} :=
  .mk (ULift.{u+1} (Fin k)) fun i => f i.down

theorem seqMem {k : ℕ} {f : Fin k → S.{u}} :
    t ∈ setSeq k f ↔ ∃ i, t.Equiv (f i) :=
  ⟨fun ⟨i,h⟩ => ⟨i.down,h⟩,fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩⟩

def Tree.out : Tree → S.{u}
  | .pair a b => pairSet a.out b.out
  | .seq k f => setSeq k fun i => (f i).out

def numer (n : ℕ) : Tree := .seq n fun i => numer i.val
termination_by n

theorem numeral (N : Clock O) (down : ∀ n ∈ O, Normalize.sub n O) (k : ℕ) :
    (Tree.out.{u} (numer k)).Equiv (N.tick k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    apply PSet.Mem.ext
    intro x
    rw [numer,Tree.out,seqMem,ticks down (N := N) (.refl (N.tick k))]
    exact exists_congr fun i => ⟨fun h => h.trans (ih _ i.isLt),fun h => h.trans (ih _ i.isLt).symm⟩

theorem smallEach {α : Type} [Countable α] (p : Hull.{u} → α → Prop)
    (q : ∀ a, ∀ᶠ M in club, p M a) : ∀ᶠ M in club, ∀ a, p M a := by
  filter_upwards [each (fun M (a : ULift.{u} α) => p M a.down) (fun a => q _)] with M h
  exact fun a => h ⟨a⟩

variable {P : Type u} [Preorder P] {e : Presentation P B} {F : FilterOn M P}

def Correct (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] (P : Type u)
    [Preorder P] (e : Presentation P B) (κ θ : Cardinal.{u}) (t : Tree) :=
  Own M t.ground ∧ ∀ (F : FilterOn M P) (G : Generic M B) (m : Interpretation G κ θ),
    Link e F m → (old M t.ground).Equiv (Tree.out.{u} t)

theorem treeClub (e : Presentation P B) (κ θ : Cardinal.{u}) (t : Tree) :
    ∀ᶠ M in club, Correct M B P e κ θ t := by
  induction t with
  | pair a b ha hb =>
    filter_upwards [ha,hb,own (Tree.ground.{u} (.pair a b))] with M u v h
    refine ⟨h,fun F G m l => ?_⟩
    rw [Tree.ground,Tree.out]
    exact (l.toChart.oldPair u.1 v.1).trans (pairSet_congr (u.2 _ _ _ l) (v.2 _ _ _ l))
  | seq k f ih =>
    filter_upwards [smallEach (fun M i => Correct M B P e κ θ (f i)) ih,
      own (Tree.ground.{u} (.seq k f)),each (fun M (i : Digit.{u} k) => Has M i)
        (fun _ => has _)] with M a b d
    refine ⟨b,fun F G m l => ?_⟩
    apply PSet.Mem.ext
    intro z
    rw [Tree.ground,old_mem,Tree.out,seqMem]
    exact ⟨fun ⟨i,_,h⟩ => ⟨i.down,h.trans ((a i.down).2 _ _ _ l)⟩,
      fun ⟨i,h⟩ => ⟨⟨i⟩,d _,h.trans ((a i).2 _ _ _ l).symm⟩⟩

end IU1795.Ordinary.Fourth
end
