import RR.ModelStair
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

def sigma (n : N M) (f : Fn M) := iter 0 (fun i z => plus z (f i)) n

theorem sigmaD {w : Γ → N M} {F : Γ → Fn M} (r : Num A w) (d : FnV A F) :
    Num A (fun t => sigma (w t) (F t)) :=
  Num.iter (s:=fun t i z => plus z (F t i)) (Num.const _) r
    ((Num.norm (V.last _)).add (Num.up d))

theorem sigmaStep (d : Inside f) : Step (fun i z => plus z (f i)) :=
  fun i z => z.add ((FnV.fixed d).call i)

theorem sigma0 (d : Inside f) : sigma 0 f = 0 := iter_zero _ (sigmaStep d)

theorem sigmaS (d : Inside f) (n : N M) : sigma (S n) f = plus (sigma n f) (f n) :=
  iter_succ _ (sigmaStep d) _

theorem sigma_mono (u : Inside a) (v : Inside b) (l : ∀ i, i < n → a i ≤ b i) :
    sigma n a ≤ sigma n b := by
  apply D.ind (r:=fun k => k ≤ n → sigma k a ≤ sigma k b) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const n)).imp ((sigmaD i (FnV.fixed u)).le (sigmaD i (FnV.fixed v)))
  · intro _
    rw [sigma0 u,sigma0 v]
    exact refl _
  intro j h t
  rw [sigmaS u,sigmaS v]
  exact sum_mono (h (le_of_lt (Sle.mp t))) (l j (Sle.mp t))

theorem sigma_eq (u : Inside a) (v : Inside b) (l : ∀ i, i < n → a i = b i) :
    sigma n a = sigma n b := anti (sigma_mono u v fun i t => Or.inl (l i t))
      (sigma_mono v u fun i t => Or.inl (l i t).symm)

theorem inside_add (u : Inside a) (v : Inside b) : Inside (fun i => plus (a i) (b i)) :=
  graph_exists (((FnV.fixed u).call (Num.norm (V.root M))).add
    ((FnV.fixed v).call (Num.norm (V.root M))))

theorem sigma_add (u : Inside a) (v : Inside b) (n : N M) :
    sigma n (fun i => plus (a i) (b i)) = plus (sigma n a) (sigma n b) := by
  have t := inside_add u v
  apply D.ind (r:=fun k => sigma k (fun i => plus (a i) (b i)) =
    plus (sigma k a) (sigma k b)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (sigmaD i (FnV.fixed t)).eq ((sigmaD i (FnV.fixed u)).add (sigmaD i (FnV.fixed v)))
  · rw [sigma0 t,sigma0 u,sigma0 v,p0]
  intro i h
  rw [sigmaS t,sigmaS u,sigmaS v,h,add_swap]

def times (n d : N M) := sigma n (fun _ => d)
theorem timesD {v w : Γ → N M} (l : Num A v) (r : Num A w) :
    Num A (fun z => times (v z) (w z)) :=
  sigmaD (F:=fun z _ => w z) l r.up
theorem times0 (n : N M) : times 0 n = 0 := sigma0 (inside_const _)
theorem timesS (m n : N M) : times (S m) n = plus (times m n) n := sigmaS (inside_const _) m
theorem times_add (k m n : N M) : times k (plus m n) = plus (times k m) (times k n) :=
  sigma_add (inside_const _) (inside_const _) _
theorem add_times (m n k : N M) : times (plus m n) k = plus (times m k) (times n k) := by
  apply D.ind (r:=fun j => times (plus m j) k = plus (times m k) (times j k)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (timesD ((Num.const _).add i) (Num.const _)).eq
      ((Num.const _).add (timesD i (Num.const _)))
  · rw [p0,times0,p0]
  intro i h
  rw [ps,timesS,timesS,h,add_assoc]

theorem times_zero (n : N M) : times n 0 = 0 := by
  apply D.ind (r:=fun k => times k 0 = 0) _ (times0 _) _ n
  · exact (timesD (Num.norm (V.root M)) (Num.const _)).eq (Num.const _)
  intro i h
  rw [timesS,p0,h]

end Lottery

end Listing
end RR.Internal
