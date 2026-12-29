import RR.ModelSpectral
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

variable {E : Real M → Prop}

def ind (E : Real M → Prop) (x : Real M) : N M := if E x then 1 else 0
theorem indM (h : Region M E) : Measured (ind E) :=
  fun x => Num.cond (h x) (Num.const _) (Num.const _)
theorem indW (h : Local n E) : Window n (ind E) := by
  intro x y z
  have t : E x ↔ E y := ⟨h x y z,h y x (fun i a => (z i a).symm)⟩
  simp only [ind,t]
theorem tally_eq (P : N M → Prop) (n : N M) :
    sigma n (fun i => if P i then 1 else 0) = tally P n := by
  have e : (fun (i z : N M) => plus z (if P i then 1 else 0)) =
      (fun i z => if P i then S z else z) := by
    funext i z
    split
    · exact plus_one _
    exact p0 _
  unfold sigma
  rw [e]
  rfl

theorem ind_mass (c : Coins m) (u : Region M E) (v : Local c.width E) :
    mass c (ind E) = size E c.width := by
  unfold mass ind
  rw [tally_eq (fun i => E (point c i))]
  symm
  apply Card.value
  have d : LocalPred M (fun i => E (point c i)) := fun i => u (pointD c i)
  apply (tally_card d m).map (look_in c.list)
  · intro i j t l
    exact c.full.1 i j t.2 l.2
  intro z
  constructor
  · rintro ⟨x,rfl,h⟩
    exact ⟨_,⟨v x _ (fun i t => (point_eq c x _ t).symm) h,(Grid.digit_get c x).1⟩,
      (Grid.digit_get c x).2⟩
  rintro ⟨i,⟨h,l⟩,rfl⟩
  exact ⟨_,(level_iff _ _).mp (c.full.has l),h⟩

theorem ind_dot (c : Coins m) (u : Region M E) (v : Local c.width E) :
    dot c (ind E) (ind E) = size E c.width := by
  rw [←ind_mass c u v,dot]
  apply congrArg (mass c)
  funext x
  unfold ind
  split
  · exact times_one _
  exact times0 _

theorem size_max (u : Region M E) (n : N M) : size E n ≤ pow n :=
  (size_card u n).subset (level_count n) (fun _ ⟨x,h,_⟩ => ⟨x,h⟩)

theorem dot_partial (c : Coins m) {A : N M → Real M → N M} (u : Scalar A)
    (p : Measured H) (b : N M) :
    dot c (partialSum A b) H = sigma b (fun i => dot c (A i) H) := by
  have y : Inside (fun i => dot c (A i) H) :=
    graph_exists (dotScalar c u p (Num.norm (V.root M)))
  apply D.ind (r:=fun j => dot c (partialSum A j) H = sigma j (fun i => dot c (A i) H)) _ _ _ b
  · let i := Num.norm (V.root M)
    exact (dotScalar c (X:=partialSum A) (sumD u) p i).eq (sigmaD i (FnV.fixed y))
  · rw [sum0 u,sigma0 y]
    change dot c (constant 0) H = 0
    rw [const_dot c p,times0]
  intro i ih
  rw [sumS u,dot_plus c (Scalar.row (sumD u) i) (u.row i) p,ih,sigmaS y]

theorem crowd_lower (c : Coins m) (r : Rays M) (u : Region M E) (d : N M)
    (a : Local c.width (crowd r d E)) :
    times d (size (crowd r d E) c.width) ≤
    interaction c r (eight d) (ind E) (ind (crowd r d E)) := by
  let Y := fun s => pull r s (ind E)
  have w : Scalar Y := fun i x => indM u (r.actD i x)
  have p : Region M (crowd r d E) := crowdR r d u
  rw [interaction,←dot_partial c (A:=Y) w (indM p),←ind_mass c p a,
    ←const_dot c (indM p)]
  have g {f : Real M → N M} (h : Measured f) :
      Measured (fun x => times (f x) (ind (crowd r d E) x)) :=
    fun x => timesD (h x) (indM p x)
  apply mass_mono c (F:=fun x => times d (ind (crowd r d E) x)) (H:=fun x => times (partialSum Y (eight d) x) (ind (crowd r d E) x)) (g (f:=constant d) (constM d)) (g (f:=partialSum Y (eight d)) (Scalar.row (sumD w) _))
  intro x
  change times d (ind (crowd r d E) x) ≤ times (partialSum Y (eight d) x) (ind (crowd r d E) x)
  by_cases h : crowd r d E x
  · apply Grid.scaled_mono
    unfold partialSum Y pull ind
    rw [tally_eq (fun i => E (r.act i x))]
    exact .inr h
  rw [ind,ite_eq_right h,times_zero,times_zero]
  exact refl _

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
