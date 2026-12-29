import RR.ModelCubeSeparation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

variable {X Y : Real M}

def appendBit (r : Real M) (i a : N M) :=
  if bit r i = 0 then ev a else S (ev a)

def rank (r : Real M) := iter 0 (appendBit r)

theorem rank_step (r : Real M) : Step (appendBit r) :=
  fun a b => Num.cond ((bitD (RV.const _) a).eq (Num.const _)) (b.add b) (b.add b).s

theorem rankD {r : Γ → Real M} (v : RV A r) (u : Num A i) :
    Num A (fun z => rank (r z) (i z)) := by
  have w := Num.norm (V.last A.up)
  have h := bitD v.up.up (Num.norm (V.last A)).up
  exact Num.iter (s:=fun z => appendBit (r z)) (Num.const _) u
    (Num.cond (h.eq (Num.const _)) (w.add w) (w.add w).s)

theorem rank_zero (r : Real M) : rank r 0 = 0 := iter_zero _ (rank_step _) 

theorem rank_next (r : Real M) (n : N M) :
    rank r (S n) = appendBit r n (rank r n) := iter_succ _ (rank_step _) _

theorem rank_interval (r : Real M) (n : N M) :
    ev (rank r n) ≤ rank r (S n) ∧ rank r (S n) ≤ S (ev (rank r n)) := by
  rw [rank_next,appendBit]
  split
  · exact ⟨refl _,.inr (next _)⟩
  exact ⟨.inr (next _),refl _⟩

theorem rank_grow (r : Real M) (u : rank r n < a) (m : N M) :
    rank r (plus n m) < stretch a m := by
  apply D.ind (r:=fun i => rank r (plus n i) < stretch a i) _ _ _ m
  · have t := Num.norm (V.root M)
    exact (rankD (RV.const _) ((Num.const _).add t)).lt (stretchD (Num.const _) t)
  · rw [p0,stretch_zero];exact u
  intro i h
  rw [ps,stretch_s]
  exact llt (rank_interval _ _).2 (evlt h)

theorem rank_bound (r : Real M) (n : N M) : rank r n < pow n := by
  have t := rank_grow r (n:=0) (a:=1) (by rw [rank_zero];exact next _) n
  rwa [zp] at t

theorem rank_agree (v : Agree X Y n) : rank X n = rank Y n := by
  apply D.ind (r:=fun i => i ≤ n → rank X i = rank Y i) _ _ _ n (refl _)
  · have z := Num.norm (V.root M)
    exact (z.le (Num.const _)).imp ((rankD (RV.const _) z).eq (rankD (RV.const _) z))
  · intro _;rw [rank_zero,rank_zero]
  intro i h u
  rw [rank_next,rank_next,appendBit,appendBit,v _ (Sle.mp u),h (ll (.inr (next _)) u)]

theorem step_rank_inj (h : rank X (S n) = rank Y (S n)) :
    rank X n = rank Y n ∧ bit X n = bit Y n := by
  have g {X Y : Real M} (v : rank X (S n) = rank Y (S n)) : rank X n ≤ rank Y n := by
    apply (total _ _).resolve_right
    intro b
    exact nlt (ll (rank_interval _ _).1 (ll (.inl v) (rank_interval _ _).2)) (evlt b)
  have p := anti (g h) (g h.symm)
  refine ⟨p,?_⟩
  rw [rank_next,rank_next,appendBit,appendBit,p] at h
  have q (a : N M) : a ≠ S a := fun e => nlt (.inl e.symm) (next _)
  have r (Z : Real M) : bit Z n = 0 ∨ bit Z n = 1 := by unfold bit;split <;> simp
  rcases r X with u|u <;> rcases r Y with v|v <;> simp [u,v,nz,q,Ne.symm (q _)] at h ⊢

theorem rank_inj (h : rank X n = rank Y n) : Cyl X n = Cyl Y n := by
  apply D.ind (r:=fun i => rank X i = rank Y i → Cyl X i = Cyl Y i) _ _ _ n h
  · have z := Num.norm (V.root M)
    exact ((rankD (RV.const _) z).eq (rankD (RV.const _) z)).imp
      ((cylD (RV.const _) z).eq (cylD (RV.const _) z))
  · exact fun _ => cyl_eq (fun i r => (lt0 i r).elim)
  intro i ih u
  have t := step_rank_inj u
  rw [cyl_extend,cyl_extend,ih t.1,t.2]

end RR.Internal.Cubical
