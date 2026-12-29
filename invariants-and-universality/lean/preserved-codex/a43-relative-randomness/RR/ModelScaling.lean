import RR.ModelExceptional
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

theorem strip {a b d : N M} (t : plus d a ≤ plus d b) : a ≤ b :=
  (total _ _).resolve_right fun h => ne_of_lt (llt t (strictR _ h)) rfl
theorem sigma_times (q : N M) (u : Inside f) (n : N M) :
    sigma n (fun i => times q (f i)) = times q (sigma n f) := by
  have v : Inside (fun i => times q (f i)) := graph_exists
    (timesD (Num.const _) ((FnV.fixed u).call (Num.norm (V.root M))))
  apply D.ind (r:=fun j => sigma j (fun i => times q (f i)) = times q (sigma j f)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (sigmaD i (FnV.fixed v)).eq (timesD (Num.const _) (sigmaD i (FnV.fixed u)))
  · rw [sigma0 v,sigma0 u,times_zero]
  intro i h
  rw [sigmaS v,h,sigmaS u,times_add]

def scale (q : N M) (F : Real M → N M) (x : Real M) := times q (F x)
theorem scaleM (q : N M) (u : Measured F) : Measured (scale q F) :=
  fun y => timesD (Num.const _) (u y)
theorem dot_scale (c : Coins m) (q : N M) (u : Measured F) (v : Measured H) :
    dot c (scale q F) H = times q (dot c F H) := by
  simp only [dot,mass,scale,←Grid.chain]
  have w : Measured (fun x => times (F x) (H x)) := fun x => timesD (u x) (v x)
  exact sigma_times q (measured_in c (F:=fun x => times (F x) (H x)) w) _

theorem dot_scaled (c : Coins m) (q : N M) (u : Measured F) (v : Measured H) :
    dot c (scale q F) (scale q H) = times (times q q) (dot c F H) := by
  rw [dot_scale c q u (scaleM q v),dot_comm,dot_scale c q v u,dot_comm c H F,Grid.chain]

theorem norm_scale (c : Coins m) (q : N M) (u : Measured F) (v : Measured H) :
    norm c (scale q F) (scale q H) = times (times q q) (norm c F H) := by
  apply cancel (a:=plus (dot c (scale q F) (scale q H)) (dot c (scale q H) (scale q F)))
  rw [norm_eq c (scaleM q u) (scaleM q v)]
  simp only [dot_scaled c q u u,dot_scaled c q u v,dot_scaled c q v u,dot_scaled c q v v,
    ←times_add,norm_eq c u v]

def Credit (c : Coins m) (F H U W₁ : Real M → N M) (l q : N M) :=
  times l (plus (dot c F U) (dot c H W₁)) ≤
    plus (times l (plus (dot c F W₁) (dot c H U))) q

theorem sym_credit {l q : N M} (a : Credit c F H U W₁ l q) :
    Credit c U W₁ F H l q := by
  unfold Credit at *
  rw [dot_comm c U,dot_comm c W₁,dot_comm c U,dot_comm c W₁,comm (dot c H U)]
  exact a

theorem orth_credit (w : Orth c F H U W₁) (l : N M) : Credit c F H U W₁ l 0 := by
  unfold Credit
  rw [w,p0]
  exact refl _

theorem credit_raise {l q d : N M} (a : Credit c F H U W₁ l q) (b : q ≤ d) :
    Credit c F H U W₁ l d := ll a (monoR _ b)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
