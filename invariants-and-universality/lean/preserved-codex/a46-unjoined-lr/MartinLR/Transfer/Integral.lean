import MartinLR.Transfer.Refine

/-! A positive finite step table gives a total binary integral relation
in each direction, via the internal compactness theorem. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 220000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Steps

theorem cross {b : N M} (h : 0 < n) (d : Inside f) (z : b ≤ sigma n f) :
    ∃ i, i < n ∧ sigma i f ≤ b ∧ b ≤ sigma (S i) f := by
  rcases casesN n with rfl|⟨k,rfl⟩
  · exact (ir _ h).elim
  let P := fun i => b ≤ sigma (S i) f
  obtain ⟨i,v,t⟩ := Machine.least (P:=P)
    ((Num.const _).le (sigmaD (Num.norm (V.root M)).s (FnV.fixed d))) ⟨k,z⟩
  refine ⟨i,ltS.mpr ((IU823FO.total _ _).resolve_right (fun l => t k l z)),?_,v⟩
  rcases casesN i with rfl|⟨j,rfl⟩
  · rw [sigma0 d]; exact zle _
  exact le_of_lt ((IU823FO.total _ _).resolve_left (t _ (next _)))

theorem compact {F : N M → Real M → Prop} (d : ChoiceDef M F)
    (l : ∀ n, Local n (F n)) (u : ∀ i j, i ≤ j → ∀ x, F j x → F i x)
    (g : ∀ n, ∃ x, F n x) : ∃ x, ∀ n, F n x := by
  apply Classical.byContradiction
  intro t
  have k (x) : ∃ n, ¬F n x :=
    Classical.byContradiction fun e => t ⟨x,fun n => not_not.mp fun z => e ⟨n,z⟩⟩
  obtain ⟨n,w⟩ := bounded_stage (P:=fun n x => ¬F n x)
    (fun i x => (d i x).neg) (fun n => (l n).neg)
    (fun i j s x b a => b (u i j s x a)) k
  obtain ⟨x,a⟩ := g n
  exact w x a

variable (B : Steps M) {I J : Γ → N M} {X Y : Γ → Real M}

theorem tableD (n : Num A I) (i : Num A J) :
    Num A (fun z => B.table (I z) (J z)) := by
  let l := Energy.powD (n.cut (Num.const B.depth))
  let a := Num.norm (V.last A)
  let b := Num.norm (V.last A.up)
  exact sigmaD (F:=fun z a => sigma (pow (IU823FO.cut (I z) B.depth))
    (fun b => if a*pow (IU823FO.cut (I z) B.depth)+b = J z then
      pow B.depth*B.w a else 0)) (Num.const _)
    (sigmaD (A:=A.up) (F:=fun z b =>
        if asN M z.2*pow (IU823FO.cut (I z.1) B.depth)+b = J z.1 then
          pow B.depth*B.w (asN M z.2) else 0) l.up
      (Num.cond (((timesD a.up l.up.up).add b).eq i.up.up)
        (timesD (Num.const _) ((FnV.fixed B.valid).call a.up)) (Num.const _)))

def holds (n : N M) (x y : Real M) :=
  B.depth ≤ n → Cell B.total (B.table n) (rank x n) (rank y n)

theorem holdsD (n : Num A I) (x : RV A X) (y : RV A Y) :
    D A (fun z => B.holds (I z) (X z) (Y z)) := by
  have d : FnV A (fun z => B.table (I z)) := B.tableD n.up (Num.norm (V.last _))
  exact ((Num.const _).le n).imp
    (((sigmaD (rankD y n) d).le (timesD ((rankD x n).add (Num.const _)) (Num.const _))).and
    ((timesD (rankD x n) (Num.const _)).le (sigmaD (rankD y n).s d)))

theorem restrict (u : n ≤ m) (w : B.holds m a y) : B.holds n a y :=
  fun b => B.narrow b u (w (ll b u))

theorem forward (a : Real M) : ∃ y, Integral B.law a y := by
  apply compact (F:=fun n y => B.holds n a y)
    (fun i y => B.holdsD i (RV.const _) y) _ (fun _ _ u _ => B.restrict u)
  · intro n
    by_cases e : B.depth ≤ n
    · have c := mul_rle (le_of_lt (rank_bound a n)) B.total
      rw [←B.normalized e] at c
      obtain ⟨i,w,l,q⟩ := cross (pow_pos _) (B.defined n) c
      obtain ⟨y,g⟩ := all_ticks w
      refine ⟨y,fun _ => ?_⟩
      rw [g]
      exact ⟨ll l (mul_rle (leP _ _) _),q⟩
    exact ⟨a,fun h => (e h).elim⟩
  intro n x y g h l
  rw [←rank_agree g]
  exact h l

theorem inverse (y : Real M) : ∃ a, Integral B.law a y := by
  apply compact (F:=fun n a => B.holds n a y)
    (fun i x => B.holdsD i x (RV.const _)) _ (fun _ _ u _ => B.restrict u)
  · intro n
    by_cases e : B.depth ≤ n
    · have c := prefix_le (B.defined n) (le_of_lt (rank_bound y n))
      rw [B.normalized e] at c
      obtain ⟨i,w,l,q⟩ := cross (n:=pow n) (pow_pos _) (inside_const B.total) c
      obtain ⟨a,g⟩ := all_ticks w
      refine ⟨a,fun _ => ?_⟩
      rw [g]
      rw [succ_add] at q
      exact ⟨q,ll l (prefix_le (B.defined n) (le_of_lt (next _)))⟩
    exact ⟨y,fun h => (e h).elim⟩
  intro n x z g h l
  rw [←rank_agree g]
  exact h l

end Steps
end CDF
end MartinLR.Transfer

