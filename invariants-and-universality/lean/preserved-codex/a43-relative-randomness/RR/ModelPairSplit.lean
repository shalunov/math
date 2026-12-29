import RR.ModelAccurateWalk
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

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

variable {E A₀ : Real M}

theorem ev_small (u : ev i < ev n) : i < n :=
  (total _ _).resolve_left (fun t => ne_of_lt (llt (sum_mono t t) u) rfl)

theorem join_agree {s : Real M} (a : Agree x y n) (b : Agree z s n) :
    Agree (join x z) (join y s) (ev n) := by
  intro j h
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact ((join_spec x z i).1.trans (a _ (ev_small h))).trans (join_spec y s i).1.symm
  exact ((join_spec x z i).2.trans (b _ (ev_small (trans (next _) h)))).trans
    (join_spec y s i).2.symm

theorem agree_parts {s : Real M} (a : Agree (join x z) (join y s) (ev n)) :
    Agree x y n ∧ Agree z s n := by
  exact ⟨fun i h => ((join_spec x z i).1.symm.trans
    (a _ (trans (next _) (evlt h)))).trans (join_spec y s i).1,
    fun i h => ((join_spec x z i).2.symm.trans (a _ (evlt h))).trans (join_spec y s i).2⟩

def onPair (J : Bi M) (v i : N M) (z : Real M) :=
  ∃ x y, z = join x y ∧ positiveAt J v i x y

theorem onPairR (u : BiD J) (v i : N M) : Region M (onPair J v i) := by
  intro Γ A Z z
  apply D.exR
  apply D.exR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  exact (eqD z.up.up (x.join y)).and (((agreeD (RV.const _) x (Num.const _)).neg).or
    ((bitD (u x y) (Num.const _)).eq (Num.const _)))

theorem paired_iff (J : Bi M) (v i : N M) (x y : Real M) :
    onPair J v i (join x y) ↔ positiveAt J v i x y := by
  constructor
  · rintro ⟨a,b,h,t⟩
    obtain ⟨rfl,rfl⟩ := join_inj h
    exact t
  exact fun p => ⟨_,_,rfl,p⟩

def Separates (J : Bi M) (v i : N M) (E A₀ : Real M) :=
  ∀ z, ¬OpenAt E 0 z →
    (onPair J v i z ↔ OpenAt A₀ 0 z) ∧ (¬onPair J v i z ↔ OpenAt A₀ 1 z)

theorem pair_split (ad : AD M) (u : BiD J) (v i n : N M) :
    ∃ E A₀, Thin (OpenAt E 0) n ∧ Separates J v i E A₀ := by
  let P := onPair J v i
  let Q := fun (j : N M) z => (j = 0 ∧ P z) ∨ (¬j = 0 ∧ ¬P z)
  have y : ChoiceDef M Q := fun j z =>
    ((j.eq (Num.const _)).and (onPairR u v i z)).or
      ((j.eq (Num.const _)).neg.and (onPairR u v i z).neg)
  obtain ⟨E,A₀,h,a⟩ := open_rows ad y n
  refine ⟨E,A₀,h,fun z b => ?_⟩
  exact ⟨by simpa [Q,P] using a z b 0,by simpa [Q,P,nz] using a z b 1⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
