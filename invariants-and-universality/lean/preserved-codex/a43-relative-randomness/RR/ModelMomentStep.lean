import RR.ModelMoment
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

variable {G : Real M → Prop} {d : N M}

theorem complementL (v : Local k G) : Local k (fun x => ¬ G x) :=
  fun x y l h q => h (v y x (fun _ t => (l _ t).symm) q)

theorem budget_zero (g : Region M G) (v : Local k G) (d : N M) : Budget (Trial.seed G) d 0 := by
  have e : Trial.seed G = ind (fun x => ¬G x) := by
    funext x
    unfold Trial.seed ind
    by_cases q : G x <;> simp [q]
  rw [e]
  refine ⟨k,indW (complementL v),?_⟩
  intro w l a h
  let c : Coins (pow w) := ⟨w,l,h⟩
  have u : Region M (fun x => ¬G x) := fun x => (g x).neg
  rw [times0,times0,stretch_zero,stretch_zero]
  exact ll (Or.inl (ind_dot c u ((complementL v).upward a))) (size_max u w)

theorem next_price {x y w : N M}
    (h : stretch x (times n (fourthPower M)) ≤ stretch (pow w) (times n (ev d)))
    (t : times (pow (fourthPower M)) y ≤ times (times (pow d) (pow d)) x) :
    stretch y (times (S n) (fourthPower M)) ≤ stretch (pow w) (times (S n) (ev d)) := by
  rw [power_left,pow_mul,power_left] at t
  rw [timesS,timesS,stretch_assoc,stretch_assoc,stretch_swap]
  apply ll (stretch_mono _ t)
  rw [stretch_swap]
  exact stretch_mono _ h

theorem budget_step (g : Region M G) (v : Local k G)
    (y : Thin (fun x => ¬G x) (ninth M)) (l : ev (ninth M) ≤ d)
    (f : Measured F) (p : Measured H) (t : ∀ x, G x → F x = 0)
    (e : ∀ x, H x = if G x then 0 else neighbor r (eight (pow d)) F x)
    (a : Budget F d n) : Budget H d (S n) := by
  obtain ⟨i,u,h⟩ := a
  obtain ⟨j,b⟩ := r.reaches_all (eight (pow d)) i
  let z := plus k (plus i j)
  have p₀ : k ≤ z := leP _ _
  have p₁ : i ≤ z := ll (leP _ _) (leQ _ _)
  have p₂ : j ≤ z := ll (leQ _ _) (leQ _ _)
  have q : Window z H := by
    intro x y w
    have c : G x ↔ G y :=
      ⟨v x y (w.mono p₀),v y x (fun _ t => (w.mono p₀ _ t).symm)⟩
    rw [e,e,c,neighborW f u b x y (w.mono p₂)]
  refine ⟨z,q,?_⟩
  intro w o s h₀
  let c : Coins (pow w) := ⟨w,o,h₀⟩
  apply next_price (h w o (ll p₁ s) h₀)
  exact sparse_contraction c r g (v.upward (ll p₀ s)) f p t e u (extend q s) (ll p₁ s)
    (fun i t => ⟨ll p₁ s,fun m a => tll ((b i t).2 m a) (ll p₂ s)⟩) l y

theorem clopen_rate (g : Region M G) (v : Local k G)
    (y : Thin (fun x => ¬G x) (ninth M)) (l : ev (ninth M) ≤ d)
    (e n : N M) :
    Budget (Trial.err (moves (pow_pos d) (pow_pos e)) G n) d n := by
  let a := moves (pow_pos d) (pow_pos e)
  have s : Scalar (Trial.err a G) := fun i x => Trial.errD _ g i x
  apply D.ind (r:=fun i => Budget (Trial.err a G i) d i)
    (budgetD s d (Num.norm (V.root M))) _ _ n
  · rw [funext (Trial.err0 a g)]
    exact budget_zero g v _
  intro i h
  exact budget_step (r:=west M) g v y l (s.row _) (s.row _)
    (fun _ w => Trial.err_good a g i w) (Trial.errS a g i) h

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
