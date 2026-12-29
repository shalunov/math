import RR.ModelDescent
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

/-- A family of computable involutions. At each coordinate there is
a single specified possible exception to strict increase. -/
structure Rays (M : Model.{u}) where
  f : N M → N M → N M
  tag : Fn M
  defn : ∀ {Γ : Type u} {A : Ctx M Γ} {X Y : Γ → N M},
    Num A X → Num A Y → Num A (fun z => f (X z) (Y z))
  tagIn : Inside tag
  pc : ∀ {o a b : Fn M}, Computes o a → Computes o b → Computes o (fun i => f (a i) (b i))
  inv : ∀ s i, f s (f s i) = i
  inc : ∀ s i, s ≠ tag i → i < f s i

def west (M : Model.{u}) : Rays M where
  f s i := cp (hop s (lo i)) (hi i)
  tag i := lo (pred (lo i))
  defn x y := (hopD x y.lo).cp y.hi
  tagIn := graph_exists (by fd)
  pc u v := (hopPC u v.left).pair v.right
  inv s i := by rw [lo_cp,hi_cp,twice,full_pair]
  inc s i e := by
    have h : plus (lo i) (hi i) < plus (hop s (lo i)) (hi i) := by
      rw [comm,comm (hop _ _)]
      exact strictR _ (rises e)
    have u := cp_lt h
    rwa [full_pair] at u

def north (M : Model.{u}) : Rays M where
  f s i := cp (lo i) (hop s (hi i))
  tag i := lo (pred (hi i))
  defn x y := y.lo.cp (hopD x y.hi)
  tagIn := graph_exists (by fd)
  pc u v := v.left.pair (hopPC u v.right)
  inv s i := by rw [lo_cp,hi_cp,twice,full_pair]
  inc s i e := by
    have h : plus (lo i) (hi i) < plus (lo i) (hop s (hi i)) := strictR _ (rises e)
    have u := cp_lt h
    rwa [full_pair] at u

namespace Rays
variable (r : Rays M)

def act (s : N M) (x : Real M) := tape (fun i => bit x (r.f s i))
theorem actD : FamilyD M r.act :=
  fun s x => FnV.tape (bitD x.up (r.defn s.up (Num.norm (V.last _))))

theorem rule (s : N M) (x : Real M) (i : N M) :
    bit (r.act s x) i = bit x (r.f s i) := by
  have t : Inside (fun j => bit x (r.f s j)) :=
    graph_exists (bitD (RV.const _) (r.defn (Num.const _) (Num.norm (V.root M))))
  rw [act,t.bit_tape,bit_bool]

theorem roundtrip (s : N M) (x : Real M) : r.act s (r.act s x) = x :=
  Real.by_bit fun i => by rw [r.rule,r.rule,r.inv]

theorem reads (s : N M) (x : Real M) : TLe (r.act s x) x :=
  ((Computes.self (bitIn x)).ap (r.pc (kon s) ident)).cong (fun i => (r.rule s x i).symm)

theorem equiv (s : N M) (x : Real M) : degree x = degree (r.act s x) := by
  have e := r.reads s (r.act s x)
  rw [r.roundtrip] at e
  exact (degree_eq _ _).mpr ⟨e,r.reads s x⟩

theorem unique (h : r.f s i ≤ i) : s = r.tag i :=
  Classical.byContradiction fun t => ne_of_lt (llt h (r.inc s i t)) rfl

theorem inject (s : N M) (h : r.f s i = r.f s j) : i = j := by
  have v := congrArg (r.f s) h
  rwa [r.inv,r.inv] at v

end Rays

theorem axes (s j : N M) (x : Real M) :
    (west M).act s ((north M).act j x) = (north M).act j ((west M).act s x) := by
  apply Real.by_bit
  intro i
  rw [Rays.rule,Rays.rule,Rays.rule,Rays.rule]
  simp only [west,north,lo_cp,hi_cp]

def moves (h : 0 < m) (v : 0 < k) : Moves M where
  m := m
  k := k
  pos := h
  aux := v
  T := (west M).act
  U := (north M).act
  back := (west M).act
  cancel := (north M).act
  stepD := (west M).actD
  shiftD := (north M).actD
  backD := (west M).actD
  cancelD := (north M).actD
  align s _ i _ := axes s i
  primary i _ := (west M).equiv i
  shifted i _ := (north M).equiv i
  back_eq i _ := (west M).roundtrip i
  cancel_eq i _ := (north M).roundtrip i

end Shift
end Lottery
end Listing
end RR.Internal
