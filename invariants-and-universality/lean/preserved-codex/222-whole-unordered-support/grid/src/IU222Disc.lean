import IU222GridGap
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


theorem nweight (a b : N M) : num (weighted a b) = num a * num b := by
  refine D.ind (r:=fun b => num (weighted a b) = num a * num b) ?_ ?_ ?_ b
  · let b := Num.norm (V.root M)
    exact (ZV.nat (weightedD (Num.const _) b)).eq ((ZV.const _).mul (ZV.nat b))
  · rw [weighted_zero,n0]; grind
  intro b t
  rw [weighted_s,nadd,t,ns]; grind

def prodN (f : Fn M) := iter 1 (fun j a => weighted a (f j))

theorem prodD {f : Γ → Fn M} {i : Γ → N M} (w : FnV A f) (v : Num A i) :
    Num A (fun x => prodN (f x) (i x)) :=
  Num.iter (s:=fun x j a => weighted a (f x j)) (Num.const _) v
    (weightedD (Num.norm (V.last _)) (w.up.up.call (Num.norm (V.last A)).up))

theorem prod0 (w : Inside f) : prodN f 0 = 1 :=
  iter_zero (s:=fun j a => weighted a (f j)) _ (fun j a => weightedD a ((FnV.fixed w).call j))

theorem prodS (w : Inside f) (n : N M) : prodN f (S n) = weighted (prodN f n) (f n) :=
  iter_succ (s:=fun j a => weighted a (f j)) _ (fun j a => weightedD a ((FnV.fixed w).call j)) n

def norm2 (u i : N M) := plus (Decode.square u) (Decode.square i)
def others (u a : N M) (i : N M) := if i = a then (1 : N M) else norm2 u i

theorem normD (u : N M) : Inside (norm2 u) :=
  graph_exists (let i := Num.norm (V.root M); (Num.const _).add (weightedD i i))

theorem othersD (u : N M) {a : Γ → N M} (w : Num A a) : FnV A (fun x => others u (a x)) := by
  let i := Num.norm (V.last A)
  exact Num.cond (i.eq w.up) (Num.const _) ((FnV.fixed (normD u)).call i)

theorem otherI (u a : N M) : Inside (others u a) :=
  graph_exists ((othersD u (Num.const a)).call (Num.norm (V.root M)))

theorem disc_eq (u a n : N M) : prodN (norm2 u) n =
    weighted (prodN (others u a) n) (if a < n then norm2 u a else 1) := by
  refine D.ind (r:=fun n => prodN (norm2 u) n =
      weighted (prodN (others u a) n) (if a < n then norm2 u a else 1)) ?_ ?_ ?_ n
  · let i := Num.norm (V.root M)
    exact (prodD (FnV.fixed (normD u)) i).eq
      (weightedD (prodD (FnV.fixed (otherI u a)) i)
        (Num.cond ((Num.const a).lt i) (Num.const _) (Num.const _)))
  · rw [prod0 (normD _),prod0 (otherI _ _),ite_eq_right (nlt (zle _)),wt_one]
  intro n h
  rw [prodS (normD _),prodS (otherI _ _),h,ltS]
  by_cases l : n = a
  · subst n
    simp only [others,ite_true,ite_eq_left (refl a),ite_eq_right (nlt (refl a)),wt_one]
  have t : (a ≤ n) = (a < n) := propext
    ⟨fun e => Or.resolve_left e (Ne.symm l),fun e => .inr e⟩
  rw [t,others,ite_eq_right l,wt_assoc,wt_assoc,wt_comm _ (norm2 u n)]

end Switch
end IU222FO.Decode
