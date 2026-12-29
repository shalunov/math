import RR.ModelPartEnergy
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

def endpoint (c : Coins m) (F : Real M → N M) (i : N M) :=
  norm c (cond c F i) (cond c F 0)
theorem endpointD (c : Coins m) (u : Measured F) {I : Γ → N M} (i : Num A I) :
    Num A (fun z => endpoint c F (I z)) :=
  normScalar c (X:=cond c F) (Z:=fun _ => cond c F 0)
    (fun j x => condD c u j x) (fun _ x => cm c u _ x) i

theorem norm_both (c : Coins m) (u : Measured F) (v : Measured H) (a : Measured U) :
    norm c (fun x => plus (F x) (U x)) (fun x => plus (H x) (U x)) = norm c F H := by
  rw [orth_norm c u v a a (by rfl),norm_self,p0]

theorem endpointS (c : Coins m) (u : Measured F) (v : Window c.width F)
    (t : i < c.width) :
    endpoint c F (S i) = plus (endpoint c F i) (increment c F i) := by
  have a := (past c u v (cm c u i) (cw _ _ _) (cm c u 0)
    (extend (cw c F 0) (zle i)) t).sym
  have z := orth_norm c (cm c u i) (cm c u 0) (cm c u (S i)) (cm c u i) a
  rw [show (fun x => plus (cond c F i x) (cond c F (S i) x)) =
      (fun x => plus (cond c F (S i) x) (cond c F i x)) from funext fun _ => comm _ _,
    norm_both c (cm c u (S i)) (cm c u 0) (cm c u i)] at z
  exact z

theorem masked_bound (c : Coins m) (u : Measured F) (v : Window c.width F)
    {P : N M → Prop} (p : LocalPred M P) (a : n ≤ c.width) :
    energy c F P n ≤ endpoint c F n := by
  apply D.ind (r:=fun i => i ≤ c.width → energy c F P i ≤ endpoint c F i) _ _ _ n a
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((energyD c u p i).le (endpointD c u i))
  · intro _
    rw [energy0 c u p]
    exact zle _
  intro i ih e
  have t := Sle.mp e
  rw [energyS c u v p t,endpointS c u v t]
  apply sum_mono (ih (le_of_lt t))
  split
  · exact refl _
  exact zle _

def except (r : Rays M) (s i : N M) := s = r.tag i
theorem exceptP (r : Rays M) (s : N M) : LocalPred M (except r s) :=
  fun i => (Num.const _).eq ((FnV.fixed r.tagIn).call i)

theorem exceptD (c : Coins m) (r : Rays M) (u : Measured F)
    {I J : Γ → N M} (i : Num A I) (j : Num A J) :
    Num A (fun z => energy c F (except r (I z)) (J z)) := by
  let x := pointD c (Num.norm (V.last A))
  apply normD c (f:=fun z => part c F (except r (I z)) (J z)) (g:=fun z => flat c F (J z))
  · apply sigmaD (F:=fun z k => term c F (except r (I z.1)) k (point c (asN M z.2))) j.up
    let k := Num.norm (V.last A.up)
    exact condD c u (Num.cond (i.up.up.eq ((FnV.fixed r.tagIn).call k)) k.s k) x.up
  exact flatD c u j.up x

theorem except_in (c : Coins m) (r : Rays M) (u : Measured F) (n : N M) :
    Inside (fun s => energy c F (except r s) n) :=
  graph_exists (exceptD c r u (Num.norm (V.root M)) (Num.const _))

def totalCost (c : Coins m) (r : Rays M) (F : Real M → N M) (l n : N M) :=
  sigma l (fun s => energy c F (except r s) n)
theorem costD (c : Coins m) (r : Rays M) (u : Measured F) (l : N M)
    {I : Γ → N M} (i : Num A I) :
    Num A (fun z => totalCost c r F l (I z)) :=
  sigmaD (F:=fun z s => energy c F (except r s) (I z)) (Num.const _)
    (exceptD c r u (Num.norm (V.last _)) i.up)

theorem exceptional_bound (c : Coins m) (r : Rays M) (u : Measured F) (v : Window c.width F)
    (l : N M) (a : n ≤ c.width) : totalCost c r F l n ≤ endpoint c F n := by
  apply D.ind (r:=fun i => i ≤ c.width → totalCost c r F l i ≤ endpoint c F i) _ _ _ n a
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((costD c r u l i).le (endpointD c u i))
  · intro _
    have z : totalCost c r F l 0 = times l 0 :=
      sigma_eq (except_in c r u 0) (inside_const 0) (fun _ _ => energy0 c u (exceptP _ _))
    rw [z,times_zero]
    exact zle _
  intro i ih e
  have t := Sle.mp e
  rw [endpointS c u v t]
  refine ll (sigma_single (i:=r.tag i) (except_in c r u (S i)) (except_in c r u i)
    (increment c F i) ?_ ?_ l) (sum_mono (ih (le_of_lt t)) (refl _))
  · intro j y
    rw [energyS c u v (exceptP r j) t,ite_eq_right (show ¬except r j i from y),p0]
    exact refl _
  rw [energyS c u v (exceptP _ _) t,ite_eq_left (show except r (r.tag i) i from rfl)]
  exact refl _

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
