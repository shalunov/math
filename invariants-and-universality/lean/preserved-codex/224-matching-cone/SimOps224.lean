import Approx224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {a₀ b₀ c₀ : N M}

def feed (g h : Fn M) (i : N M) := if h i = 0 then 0 else g (cp (lo i) (pred (h i)))
def both (g h : Fn M) (i : N M) := if g i = 0 then 0 else
  if h i = 0 then 0 else S (cp (pred (g i)) (pred (h i)))
def branch (g h p : Fn M) (i : N M) := if g i = 0 then 0 else
  if pred (g i) = 0 then h i else p i

theorem feedC (a : Computes o g) (b : Computes o h) : Computes o (feed g h) :=
  b.ifz (Computes.kon _) (a.ap (Computes.ident.left.pair b.prev))
theorem bothC (a : Computes o g) (b : Computes o h) : Computes o (both g h) :=
  a.ifz (Computes.kon _) (b.ifz (Computes.kon _) (a.prev.pair b.prev).succ)
theorem branchC (a : Computes o g) (b : Computes o h) (c : Computes o p) :
    Computes o (branch g h p) := a.ifz (Computes.kon _) (a.prev.ifz b c)

theorem feed_sim (a : Sim r₀ g p) (b : Sim r₀ h q) :
    Sim r₀ (feed g h) (fun i => p (q i)) := by
  intro i
  constructor
  · intro n
    rcases (b i).1 n with l|l
    · exact .inl (by rw [feed,l,ite_eq_left rfl])
    rw [feed,l,ite_eq_right (sn _),pred_s,lo_cp]
    exact (a _).1 n
  apply ((b i).st.and (a (q i)).st).imp
  intro w u
  rw [feed,u.1,ite_eq_right (sn _),pred_s,lo_cp,u.2]

theorem both_sim (a : Sim r₀ g p) (b : Sim r₀ h q) :
    Sim r₀ (both g h) (fun i => cp (p i) (q i)) := by
  intro i
  constructor
  · intro n
    rcases (a i).1 n with l|l
    · exact .inl (by rw [both,l,ite_eq_left rfl])
    rw [both,l,ite_eq_right (sn _),pred_s]
    rcases (b i).1 n with v|v
    · exact .inl (by rw [v,ite_eq_left rfl])
    exact .inr (by rw [v,ite_eq_right (sn _),pred_s])
  apply ((a i).st.and (b i).st).imp
  intro w u
  simp only [both,u.1,u.2,ite_eq_right (sn _),pred_s]

theorem branch_sim {f k : Fn M} (a : Sim r₀ g p) (b : Sim r₀ h q) (c : Sim r₀ f k) :
    Sim r₀ (branch g h f) (fun i => if p i = 0 then q i else k i) := by
  intro i
  change Tracks _ _ i (if p i = 0 then q i else k i)
  constructor
  · intro n
    rcases (a i).1 n with l|l
    · exact .inl (by rw [branch,l,ite_eq_left rfl])
    rw [branch,l,ite_eq_right (sn _),pred_s]
    split
    · exact (b i).1 n
    exact (c i).1 n
  apply ((a i).st.and ((b i).st.and (c i).st)).imp
  intro w u
  rw [branch,u.1,ite_eq_right (sn _),pred_s,u.2.1,u.2.2]
  split <;> rfl

end Joined224
