import AlgColumns824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p q : Program M}

def branchLine (q : Program M) (k r : Nat) (dest : M.obj) :=
  M.mem (number M k) q.len ∧ M.app q.op (number M k) = M.one ∧
    M.app q.reg (number M k) = M.one ∧ M.app q.yes (number M k) = dest ∧
    M.app q.no (number M k) = number M r

def front (twice : Bool) (q : Program M) (A B : M.obj) :=
  machineLine q 0 1 0 3 1 ∧ machineLine q 1 (if twice then 0 else 1) (if twice then 1 else 0) (if twice then 2 else 5) 2 ∧ machineLine q 2 0 1 0 0 ∧
  branchLine q 3 4 (M.app A M.empty) ∧ machineLine q 4 0 0 3 0 ∧
  branchLine q 5 6 (M.app B M.empty) ∧ machineLine q 6 0 0 5 0

def fork (q : Program M) (A B : M.obj) := front false q A B

include h
theorem dyn_table (f : Nat → O M) (k : Nat) :
    ∃ T, M.Map T (number M k) M.omega ∧
      ∀ i, i < k → M.app T (number M i) = (f i).val := by
  induction k with
  | zero => exact ⟨M.empty,⟨fun _ p => False.elim (h.empty_spec _ p),
        fun _ p => False.elim (h.empty_spec _ p)⟩,fun _ p => False.elim (Nat.not_lt_zero _ p)⟩
  | succ k ih =>
    obtain ⟨U,m,u⟩ := ih
    obtain ⟨T,l,b,g⟩ := grow_table h m (f k).property
    refine ⟨T,l,?_⟩
    intro i e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|t
    · exact b
    obtain ⟨_,_,z⟩ := fixed_table h id k
    exact (g _ (z _ t).1).trans (u i t)

theorem front_exists (twice : Bool) (a : program p) (b : program q) :
    ∃ r A B, program r ∧ front twice r A B ∧ relocation p r A ∧ relocation q r B := by
  obtain ⟨D,K,A,B,nk,i,j,e,t⟩ := both_blocks h (number_nat h 7) a.1 b.1
  let op : Nat → Nat := fun k => match k with | 1 => if twice then 0 else 1 | 2 | 4 | 6 => 0 | _ => 1
  let reg : Nat → Nat := fun k => match k with | 1 => if twice then 1 else 0 | 2 | 3 | 5 => 1 | _ => 0
  let no : Nat → Nat := fun k => match k with | 0 => 1 | 1 => 2 | 3 => 4 | 5 => 6 | _ => 0
  let yes : Nat → O M := fun k => match k with
    | 0 | 4 => three h
    | 1 => if twice then two h else next h (four h)
    | 6 => next h (four h)
    | 3 => ⟨_,(e.1.2 _ h.zero_nat).1⟩
    | 5 => ⟨_,(t.1.2 _ h.zero_nat).1⟩
    | _ => zero h
  obtain ⟨O,mo,o⟩ := fixed_table h op 7
  obtain ⟨R,mr,g⟩ := fixed_table h reg 7
  obtain ⟨N,mn,c⟩ := fixed_table h no 7
  obtain ⟨Y,my,d⟩ := dyn_table h yes 7
  obtain ⟨I,mi,ii⟩ := h.tabulate (D := M.omega) (Y := M.omega) (fun i j => j = i) (.eq 0 2)
    (fun _ => M.empty) (fun _ _ _ _ => Iff.rfl) (fun _ ni => ⟨_,ni,rfl,fun _ x => x⟩)
  obtain ⟨u,mu,u₀,u₁,u₂⟩ := twin_column h a.1 b.1 i j e t mi mi mo a.2.1 b.2.1
  obtain ⟨v,mv,v₀,v₁,v₂⟩ := twin_column h a.1 b.1 i j e t mi mi mr a.2.2.1 b.2.2.1
  obtain ⟨w,mw,w₀,w₁,w₂⟩ := twin_column h a.1 b.1 i j e t e.1 t.1 my a.2.2.2.1 b.2.2.2.1
  obtain ⟨z,mz,z₀,z₁,z₂⟩ := twin_column h a.1 b.1 i j e t e.1 t.1 mn a.2.2.2.2 b.2.2.2.2
  let r : Program M := ⟨K,u,v,w,z⟩
  refine ⟨r,A,B,⟨nk,mu,mv,mw,mz⟩,?_,⟨e.1,e.2.1,?_⟩,⟨t.1,t.2.1,?_⟩⟩
  · have column (k : Nat) (l : k < 7) :
        M.mem (number M k) r.len ∧ M.app r.op (number M k) = number M (op k) ∧
        M.app r.reg (number M k) = number M (reg k) ∧ M.app r.yes (number M k) = (yes k).val ∧
        M.app r.no (number M k) = number M (no k) := by
      have s := (o k l).1
      exact ⟨j _ (i _ s),(u₀ _ s).trans (o k l).2,(v₀ _ s).trans (g k l).2,
        (w₀ _ s).trans (d k l),(z₀ _ s).trans (c k l).2⟩
    cases twice <;> exact ⟨column 0 (by decide),column 1 (by decide),column 2 (by decide),
      column 3 (by decide),column 4 (by decide),column 5 (by decide),column 6 (by decide)⟩
  · intro x l
    exact ⟨(u₁ x l).trans (ii _ (a.2.1.2 _ l).1),(v₁ x l).trans (ii _ (a.2.2.1.2 _ l).1),
      w₁ x l,z₁ x l⟩
  · intro x l
    exact ⟨(u₂ x l).trans (ii _ (b.2.1.2 _ l).1),(v₂ x l).trans (ii _ (b.2.2.1.2 _ l).1),
      w₂ x l,z₂ x l⟩
theorem fork_exists (a : program p) (b : program q) :
    ∃ r A B, program r ∧ fork r A B ∧ relocation p r A ∧ relocation q r B :=
  front_exists h false a b
end Brief824.Degree
