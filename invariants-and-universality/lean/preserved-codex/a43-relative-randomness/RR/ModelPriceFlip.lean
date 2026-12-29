import RR.ModelJointWalk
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

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

variable {T Z₀ : Real M → Prop}

theorem pieces (u : Region M T) (v : Local n T) :
    plus (size T n) (size (fun x => ¬T x) n) = pow n := by
  rw [←whole n]
  symm
  exact size_add u (fun x => (u x).neg) v (fun _ h t => t h)
    (fun x => ⟨fun _ => Classical.em (T x),fun _ => trivial⟩)

theorem flip_debit {p q v t : N M} (e : plus p v = plus q t) (h : Debit n p q b d) :
    Debit n t v b d := by
  have a : plus (stretch p b) (stretch v b) = plus (stretch q b) (stretch t b) := by
    rw [←stretch_add,←stretch_add,e]
  apply strip (d:=stretch q b)
  rw [←a]
  exact ll (monoL _ h) (Or.inl (by ac_rfl))

theorem flip_price (h : Price T Z₀ b d) :
    Price (fun x => ¬Z₀ x) (fun x => ¬T x) b d := by
  intro k
  obtain ⟨n,P,Q,u,l,v,t,g,p,f⟩ := h k
  refine ⟨n,fun x => ¬Q x,fun x => ¬P x,fun x => (v x).neg,t.neg,fun x => (u x).neg,l.neg,
    p.sub (fun _ a => ⟨not_not.mp a.2,a.1⟩),g.sub (fun _ a => ⟨not_not.mp a.2,a.1⟩),?_⟩
  exact flip_debit ((pieces u l).trans (pieces v t).symm) f

theorem close_open (B : Real M) (k : N M) :
    ∃ j, Thin (fun x => OpenAt B 0 x ∧ ¬stage B 0 j x) k := by
  obtain ⟨j,t⟩ := near_stage B 0 k
  let P := fun n => Tail B 0 j (plus j n)
  have a : ChoiceDef M P := fun n x =>
    (stageD (RV.const _) (Num.const _) ((Num.const _).add n) x).and
      (stageD (RV.const _) (Num.const _) (Num.const _) x).neg
  have e : nested P := fun h _ p => ⟨stage_mono (monoR _ h) _ p.1,p.2⟩
  have v (n) : Local (plus j n) (P n) := tailL B 0 (leP _ _)
  have q := union_price a e (fun n => (v n).overt)
    (fun n => clopen_thin (tailR _ _ _ _) (v n) (near_tail t (leP _ _)))
  refine ⟨j,q.sub ?_⟩
  rintro x ⟨h,z⟩
  obtain ⟨n,c⟩ := (covered _ _ _).mp h
  exact ⟨n,stage_mono (leQ _ _) _ c,z⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
