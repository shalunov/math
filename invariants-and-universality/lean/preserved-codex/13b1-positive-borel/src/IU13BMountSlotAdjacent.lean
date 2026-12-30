import IU13BMountSlotThrough
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}

open Rule5.Frame.Uniform
variable {g' : M.obj}

def Starts (M : ZFCModel.{0}) (x : M.obj) := ∃ v, x = M.ordered M.empty v

def Adjacent (M : ZFCModel.{0}) (x y : M.obj) :=
  ∃ i u v, x = M.ordered i u ∧ y = M.ordered (M.succ i) v

theorem empty_formula (i : Nat) :
    Scope.codesIn (fun V _ r => r i = V.empty) := by
  apply Scope.changeCode (Scope.ciBall i (Scope.ciNot (Scope.ciEq 0 0)))
  intro V _ r
  constructor
  · intro h
    exact V.laws.ext _ _ fun z =>
      ⟨fun e => (h _ e rfl).elim,fun e => (V.laws.empty_spec _ e).elim⟩
  intro e z hz
  rw [e] at hz
  exact (V.laws.empty_spec _ hz).elim

theorem starts_formula (i : Nat) :
    Scope.codesIn (fun V _ r => Starts V (r i)) := by
  obtain ⟨φ,ev⟩ := Scope.ciSome (Scope.ciSome (Scope.ciAnd (empty_formula 1)
    (Scope.ciOrdered (i+2) 1 0)))
  refine ⟨φ,fun V U tr r m => (ev V U tr r m).trans ?_⟩
  change (∃ a, V.mem a U ∧ ∃ b, V.mem b U ∧ a = V.empty ∧ r i = V.ordered a b) ↔ _
  constructor
  · rintro ⟨_,_,v,_,rfl,e⟩
    exact ⟨v,e⟩
  rintro ⟨v,e⟩
  have z := m i
  rw [e] at z
  have both := Current.fields tr z
  exact ⟨_,both.1,v,both.2,rfl,e⟩

theorem adjacent_formula (i j : Nat) :
    Scope.codesIn (fun V _ r => Adjacent V (r i) (r j)) := by
  obtain ⟨φ,ev⟩ := Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciSome
    (Scope.ciAnd (Scope.ciOrdered (i+4) 3 2)
      (Scope.ciAnd (next_code 3 1) (Scope.ciOrdered (j+4) 1 0))))))
  refine ⟨φ,fun V U tr r m => (ev V U tr r m).trans ?_⟩
  change (∃ a, V.mem a U ∧ ∃ b, V.mem b U ∧ ∃ c, V.mem c U ∧ ∃ d, V.mem d U ∧
    r i = V.ordered a b ∧ c = V.succ a ∧ r j = V.ordered c d) ↔ _
  constructor
  · rintro ⟨a,_,b,_,_,_,d,_,x,rfl,y⟩
    exact ⟨a,b,d,x,y⟩
  rintro ⟨a,b,d,x,y⟩
  have l := m i
  have h := m j
  rw [x] at l
  rw [y] at h
  have ab := Current.fields tr l
  have cd := Current.fields tr h
  exact ⟨a,ab.1,b,ab.2,_,cd.1,d,cd.2,x,rfl,y⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
