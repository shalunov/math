import IU882Quotient
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Machine
variable {Γ : Type u} {A : Ctx M Γ} {F : Γ → M.obj} {i j r : Γ → N M}

def seek (f : Fn M) (i : N M) :=
  pick (0 : N M) (Smallest fun j => f (cp i j) = 0)

def op (x : Real M) (F : M.obj) (r : N M) : Fn M :=
  let t := lo r
  let a := hi r
  let g := entry M F
  if t = 0 then bit x
  else if t = 1 then id
  else if t = S 1 then fun _ => a
  else if t = S (S 1) then fun i => S (g a i)
  else if t = S (S (S 1)) then fun i => lo (g a i)
  else if t = S (S (S (S 1))) then fun i => hi (g a i)
  else if t = S (S (S (S (S 1)))) then seek (g a)
  else if t = S (S (S (S (S (S 1))))) then fun i => g (lo a) (g (hi a) i)
  else if t = S (S (S (S (S (S (S 1)))))) then fun i => cp (g (lo a) i) (g (hi a) i)
  else if t = S (S (S (S (S (S (S (S 1))))))) then fun i =>
    iter (g (lo a) (lo i)) (fun j k => g (hi a) (cp (lo i) (cp j k))) (hi i)
  else fun i => if g (lo a) i = 0 then g (lo (hi a)) i else g (hi (hi a)) i

theorem succEq (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
theorem oneS : (1 : N M) = S 0 := rfl
theorem search_eq {a b : Fn M}
    (h : ∀ i, a (cp i (b i)) = 0 ∧ ∀ k, k < b i → a (cp i k) ≠ 0) : b = seek a := by
  funext i
  exact (pick_spec (p:=Smallest fun j => a (cp i j) = 0) (h i)
    (fun _ e => e.eq (h i))).symm

theorem row_op {x : Real M} {B : M.obj} {n r : N M} {f : Fn M}
    (h : Row (bit x) B n r f) : f = op x B r := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨a,rfl,h⟩|
    ⟨j,_,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩|
    ⟨j,k,_,_,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩|⟨j,k,l,_,_,_,rfl,h⟩ <;>
    simp only [op,lo_cp,hi_cp,oneS,succEq,sn,ite_true,ite_false] <;>
    first | exact h | exact search_eq h

theorem dSeek {f : Γ → Fn M} (h : FnV A f) (k : Num A i) :
    Num A (fun a => seek (f a) (i a)) := by
  apply Num.pick (r:=fun a => Smallest fun j => f a (cp (i a) j) = 0)
  unfold Smallest
  apply D.and (((h.up.call (k.up.cp (Num.norm (V.last _))))).eq (Num.const _))
  apply D.allN
  exact ((Num.norm (V.last _)).lt (Num.norm (V.last _)).up).imp
    ((h.up.up.call (k.up.up.cp (Num.norm (V.last _)))).eq (Num.const _)).neg

theorem dEntry (u : V A F) (v : Num A i) :
    FnV A (fun a => entry M (F a) (i a)) := FnV.rd (u.rd v.v)
theorem dOp {x : Γ → Real M} (h : RV A x) (u : V A F) (v : Num A r) :
    FnV A (fun a => op (x a) (F a) (r a)) := by
  have choose {p : Γ → Prop} [DecidablePred p] {f g : Γ → Fn M}
      (e : D A p) (l : FnV A f) (m : FnV A g) :
      FnV A (fun a => if p a then f a else g a) := by
    unfold FnV
    have ite_fn (P : Prop) [Decidable P] (a b : Fn M) (x : N M) :
        (if P then a else b) x = (if P then a x else b x) := by split <;> rfl
    simp only [ite_fn]
    exact Num.cond e.up l m
  unfold op
  dsimp only
  apply choose (v.lo.eq (Num.const _)) h.bit
  apply choose (v.lo.eq (Num.const _)) (show FnV A (fun _ => id) from Num.norm (V.last _))
  apply choose (v.lo.eq (Num.const _)) (show FnV A (fun a _ => hi (r a)) from v.hi.up)
  have i := Num.norm (V.last A)
  have g := dEntry u v.hi
  have y := g.up.call i
  apply choose (v.lo.eq (Num.const _))
  · exact y.s
  apply choose (v.lo.eq (Num.const _))
  · exact y.lo
  apply choose (v.lo.eq (Num.const _))
  · exact y.hi
  apply choose (v.lo.eq (Num.const _))
  · exact dSeek g.up i
  have l := dEntry u v.hi.lo
  have k := dEntry u v.hi.hi
  apply choose (v.lo.eq (Num.const _))
  · exact l.up.call (k.up.call i)
  apply choose (v.lo.eq (Num.const _))
  · exact (l.up.call i).cp (k.up.call i)
  apply choose (v.lo.eq (Num.const _))
  · unfold FnV
    apply Num.iter (l.up.call i.lo) i.hi
    exact k.up.up.up.call (i.lo.up.up.cp ((Num.norm (V.last _)).up.cp (Num.norm (V.last _))))
  · exact Num.cond ((l.up.call i).eq (Num.const _)) ((dEntry u v.hi.hi.lo).up.call i)
      ((dEntry u v.hi.hi.hi).up.call i)
end IU882
