import Directed.Fair
import RR.ModelCubeBernoulli
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

theorem grow (v : 0 < n) (x : N M) : x ≤ times x n := by
  have h := Energy.left_mono x (Sle.mpr v)
  exact ll (.inl (times_one _).symm) h

theorem product_strict (l : i < j) (v : 0 < n) : times i n < times j n := by
  have w := Grid.scaled_mono (Sle.mpr l) n
  rw [timesS] at w
  have h := strictR (times i n) v
  rw [p0] at h
  exact tll h w

def after (x n : N M) := minim (fun i => x < times i n)

theorem afterD (a : Num A p) (b : Num A q) : Num A (fun z => after (p z) (q z)) :=
  minD (P:=fun z i => p z < times i (q z)) (a.up.lt (timesD (Num.norm (V.last _)) b.up))

theorem after_spec (x : N M) (v : 0 < n) :
    x < times (after x n) n ∧ times (after x n) n ≤ plus x n := by
  have s := min_spec (P:=fun i => x < times i n)
    (fun i => (Num.const x).lt (timesD i (Num.const n))) ⟨S x,tll (next _) (grow v _)⟩
  refine ⟨s.1,?_⟩
  rcases casesN (after x n) with e|⟨i,e⟩
  · rw [e,times0];exact zle _
  have t : ¬x < times i n := s.2 i (by change i < after x n;rw [e];exact next _)
  rw [e,timesS]
  exact monoL _ ((total _ _).resolve_right t)

theorem precision (v : 0 < n) (k : N M) : ∃ m w z,
    times (S (S w)) n ≤ pow m ∧ plus (times w n) z = pow m ∧ stretch z k ≤ pow m := by
  let cap := plus (plus n n) n
  let m := S (S (plus n k))
  have t : stretch cap k ≤ pow m := by
    have l : n ≤ pow n := .inr (Cubical.depth_large _)
    have w : stretch n k ≤ pow (plus n k) := by
      have x := stretch_mono k l
      rwa [pow,←stretch_assoc] at x
    have e : stretch n k ≤ plus (pow (plus n k)) (pow (plus n k)) := ll w (leP _ _)
    change stretch (plus (plus n n) n) k ≤ stretch 1 (S (S (plus n k)))
    rw [stretch_add,stretch_add,stretch_s,stretch_s]
    exact sum_mono (sum_mono w w) e
  have r : cap ≤ stretch cap k := by
    rw [←power_right]
    exact grow (pow_pos _) _
  let F := fun i => times (S (S i)) n ≤ pow m
  have p : LocalPred M F := fun i => (timesD i.s.s (Num.const _)).le (Num.const _)
  have b : Bounded F := ⟨pow m,fun i z =>
    tll (next i) (ll (.inr (next _)) (ll (grow v _) z))⟩
  have e : F 0 := by
    unfold F
    rw [timesS,timesS,times0,zp]
    exact ll (leP _ _) (ll r t)
  obtain ⟨w,l,h⟩ := max_index p e b
  obtain ⟨z,u⟩ := apart (ll (Grid.scaled_mono (ll (.inr (next _)) (.inr (next (S w)))) n) l)
  refine ⟨m,w,z,l,u.symm,ll (stretch_mono _ ?_) t⟩
  apply (total _ _).resolve_right
  intro q
  apply h
  have d := monoR (times w n) (.inr q : cap ≤ z)
  unfold F
  rw [timesS,timesS,timesS,add_assoc (times w n) n n,add_assoc (times w n)]
  exact ll d (.inl u.symm)

end Product

end Directed
