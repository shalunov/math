import IU885PrefixBank
/-! The internal relation of all simultaneously admissible block descriptions. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {Q p W ρ L g m n A U I C i : M}

def Suitable (ρ m n U : M) := m ∈ₘ n ∧ ∃ I H, Previous m I ∧ Rate m H ∧ Works ρ I m n H U

def Entry (C m n U : M) := ∃ z, IsOP n U z ∧ edge C m z

def Ledger (ρ C : M) := ∀ m n U, Entry C m n U ↔ m ∈ₘ ωₘ ∧ n ∈ₘ ωₘ ∧ Suitable ρ m n U

theorem Suitable.sub (s : Suitable ρ m n U) : Sub U (power n) := by
  obtain ⟨_,_,_,_,_,_,_,a,k,_⟩ := s
  exact sub_trans k a.sub

set_option maxHeartbeats 18000000 in
theorem ledger (ρ : M) : ∃ C, Ledger ρ C := by
  obtain ⟨C,_,j⟩ := relation ωₘ (prod ωₘ (power (power ωₘ)))
    (fun m z => ∃ n U, IsOP n U z ∧ Suitable ρ m n U) (by iu884_formula)
  refine ⟨C,fun m n U => ?_⟩
  constructor
  · rintro ⟨z,p',r⟩
    obtain rfl := op_spec.mp p'
    obtain ⟨km,t,_,_,e,s⟩ := (j _ _).mp r
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp e)
    exact ⟨km,(op_mem.mp t).1,s⟩
  · rintro ⟨km,kn,s⟩
    have b : Sub U (power ωₘ) := fun _ h =>
      power_spec.mpr (sub_trans (power_spec.mp (s.sub _ h)) (nat_sub _ kn))
    exact ⟨op n U,op_spec.mpr rfl,(j _ _).mpr ⟨km,op_mem.mpr ⟨kn,power_spec.mpr b⟩,
      n,U,op_spec.mpr rfl,s⟩⟩

def ValidCode (C g m n i : M) := ∃ U, Entry C m n U ∧ ListNumber g U i
def ValidLength (C g m n : M) := ∃ i, i ∈ₘ ωₘ ∧ ValidCode C g m n i
def First (C g m n U : M) := Least (ValidLength C g m) n ∧ Entry C m n U ∧
  ∃ i, Least (ValidCode C g m n) i ∧ ListNumber g U i

theorem first (h : RepresentativeLaw Q p W ρ) (q : QuotientProjection Q p)
    (w : Nonprincipal Q W) (k : m ∈ₘ ωₘ) (u : WordIndex L g) (r : Ledger ρ C) :
    ∃ n U, First C g m n U := by
  let a : Amount M := ⟨m,nat822.mpr k⟩
  obtain ⟨I,b⟩ := previous m
  obtain ⟨n,U,t,j,e⟩ := split_bank h q w k (b.bank h k) (charge a).pos
  have s : Suitable ρ m n U := ⟨j,I,_,b,rate a,e⟩
  obtain ⟨i,ki,v⟩ := u.number t s.sub
  obtain ⟨n',l⟩ := least_index (ValidLength C g m) (by iu884_formula)
    ⟨n,t,i,ki,U,(r _ _ _).mpr ⟨k,t,s⟩,v⟩
  obtain ⟨i',y⟩ := least_index (ValidCode C g m n') (by iu884_formula) l.2.1
  obtain ⟨V,d,z⟩ := y.2.1
  exact ⟨n',V,l,d,i',y,z⟩

theorem First.unique {n' V : M} (r : Ledger ρ C) (u : WordIndex L g)
    (a : First C g m n U) (b : First C g m n' V) : n = n' ∧ U = V := by
  obtain rfl := a.1.unique b.1
  obtain ⟨i,k,v⟩ := a.2.2
  obtain ⟨j,l,w⟩ := b.2.2
  obtain rfl := k.unique l
  exact ⟨rfl,u.decode a.1.1 ((r _ _ _).mp a.2.1).2.2.sub ((r _ _ _).mp b.2.1).2.2.sub v w⟩

