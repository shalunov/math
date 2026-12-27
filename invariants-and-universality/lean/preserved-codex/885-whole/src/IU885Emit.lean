import IU885Probe
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P J K n m a b c d i j x y r X Y Z U V : M}

def CodeTable (X Y p K n l : M) := ∃ q m, Ready q m ∧ ∅ₘ ∈ₘ m ∧ Hole q ∅ₘ ∧
  (∀ a b, a ∈ₘ n → IsSucc a b → b ∈ₘ m) ∧
  (∀ a b, a ∈ₘ n → IsSucc a b → ¬a ∈ₘ l → Hole q b) ∧
  ∀ P, Sub q P → ∀ a, a ∈ₘ n → a ∈ₘ l → Line X Y p K a P

theorem code_table (s : Source p n) (w : Probes X Y) (z' : Spare p J K) :
    ∀ l, l ∈ₘ ωₘ → CodeTable X Y p K n l := by
  refine omega_induction (CodeTable X Y p K n) (by iu884_formula) ?_ ?_
  · have hn := next_nat s.1
    have v : (∅ₘ : M) ∈ₘ succ n :=
      (nat_top _ (next_nat hn) _ (successor_mem _)).resolve_left (succ_ne_zero _)
    have free (a : M) : Hole ∅ₘ a := fun _ k => zero _ (edge_iff.mp k)
    refine ⟨_,_,Ready.empty hn,v,free _,?_,fun _ _ _ _ _ => free _,fun _ _ _ _ k => (zero _ k).elim⟩
    intro a b l t
    rw [succ_eq t]
    exact (mem_succ _ _).mpr (succ_before a n s.1 l)
  rintro l _ ⟨q,m,r,z,u,t,v,k⟩
  by_cases e : l ∈ₘ n
  · obtain ⟨q',m',h,g⟩ := emit_line s w z' e q m r (t _ _ e (mem_succ _))
      (v _ _ e (mem_succ _) (mem_irrefl _))
    refine ⟨q',m',h.1,h.2.1 _ z,h.2.2.2 _ z (Ne.symm (succ_ne_zero _)) u,
      fun _ _ j a => h.2.1 _ (t _ _ j a),?_,?_⟩
    · intro a b j d f
      rw [succ_eq d]
      exact h.2.2.2 _ (t _ _ j (mem_succ _))
        (fun m => f ((mem_succ _ _).mpr (.inr (succ_inj m))))
        (v _ _ j (mem_succ _) (fun m => f ((mem_succ _ _).mpr (.inl m))))
    intro P b a j d
    rcases (mem_succ _ _).mp d with l|rfl
    · exact k _ (sub_trans h.2.2.1 b) _ j l
    exact g _ b
  refine ⟨q,m,r,z,u,t,fun _ _ j d f => v _ _ j d
    (fun m => f ((mem_succ _ _).mpr (.inl m))),?_⟩
  intro P b a j d
  rcases (mem_succ _ _).mp d with a'|rfl
  · exact k P b _ j a'
  exact (e j).elim

def Compiles (X Y p P K : M) := PairOK ∅ₘ K ∧
  ∀ a t i y z, CodeAt p a t i y z → PairOK i K ∧ Line X Y p K a P

def Bytecode (X Y p P : M) := ∃ K, Compiles X Y p P K

theorem emit {H : M → Prop} (s : Program p) (w : Probes X Y) (b : Build ∅ₘ H) :
    ∃ P, Program P ∧ H P ∧ Bytecode X Y p P := by
  obtain ⟨n,s⟩ := s
  obtain ⟨J,K,z'⟩ := spare_exists (p:=p) (n:=n) s
  obtain ⟨q,m,r,z,h,_,_,t⟩ := code_table s w z' n s.1
  obtain ⟨_,_,l,e⟩ := b q m r z h
  obtain ⟨P,k,g⟩ := totalize l.1
  exact ⟨P,k,e _ g,K,z'.2.1,fun _ _ _ _ _ j => ⟨(z'.2.2.2 _ _ _ _ _ j).1,
    t P (sub_trans l.2.2.1 g) _ (pc_valid s j) (pc_valid s j)⟩⟩
