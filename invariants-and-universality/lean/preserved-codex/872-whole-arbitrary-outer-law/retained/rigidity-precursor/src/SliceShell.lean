import SliceTuring
import SliceTables
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {o f g : Fn M}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

def mult (a b : N M) := iter 0 (fun _ j => plus j a) b
def shell (a b : N M) :=
  if a < b then plus (mult b b) a else plus (plus (mult a a) a) b

open Computes in
theorem multC (h : Computes o f) (k : Computes o g) :
    Computes o (fun i => mult (f i) (g i)) :=
  loop (s:=fun i _ j => plus j (f i)) k (kon _) (ident.right.right.add (h.ap ident.left))

theorem shellC (h : Computes o f) (k : Computes o g) :
    Computes o (fun i => shell (f i) (g i)) :=
  h.iflt k ((multC k k).add h) (((multC h h).add h).add k)

end
end IU872.ZF.To823
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
local notation "ℕₘ" => N (face z)
variable {o : Fn (face z)} {f g r t : X}

theorem mult_trace (a b : ℕₘ) : z.ops.MulTrace a.v b.v (mult a b).v := by
  obtain ⟨s,hs,ht,_⟩ := z.model.mul_total a.ok b.ok
  have e : (mult a b).v = s := by
    obtain ⟨t,ft,x,v,step⟩ := ht
    have tr : Trace 0 (fun _ i => plus i a) b t := by
      refine ⟨val_app z ft 0 0 x,?_⟩
      intro i hi
      obtain ⟨j,hj,ij,_⟩ := ft.2 i.v (z.model.succ.mpr (.inl hi))
      let u : ℕₘ := ⟨j,hj⟩
      rw [val_app z ft i u ij]
      obtain ⟨k,tk,add⟩ := step _ hi _ ij
      have d := z.model.add_eq hj a.ok add (plus_trace z u a)
      exact val_app z ft (S i) (plus u a) (d ▸ tk)
    have last := val_app z ft b ⟨s,hs⟩ v
    exact congrArg N.v (tr.unique.trans last)
  rw [e]
  exact ht

theorem shell_enc (a b : ℕₘ) : z.ops.Enc z.model.pairTable a.v b.v (shell a b).v := by
  refine (z.model.pairTable_spec _ _ _).mpr ⟨a.ok,b.ok,(shell a b).ok,?_⟩
  unfold shell
  split
  next e => exact .inl ⟨e,_,mult_trace z b b,plus_trace z _ _⟩
  next e => exact .inr ⟨e,_,_,mult_trace z a a,plus_trace z _ _,plus_trace z _ _⟩

theorem shell_eq {i j : ℕₘ} {v : X}
    (e : z.ops.Enc z.model.pairTable i.v j.v v) : v = (shell i j).v :=
  z.model.enc_val e (shell_enc z i j)

theorem enum_app (a : EnumGraph o f) {u v : Fn (face z)}
    (d : Computes o u) (e : Computes o v) :
    Semi o (fun i => z.ops.App f (u i).v (v i).v) :=
  a.app d e

theorem partial_mem (a : z.ops.Partial f) {x y : X} (e : z.ops.App f x y) :
    E x z.ops.N ∧ E y z.ops.N := by
  obtain ⟨_,_,hi,hj,eq⟩ := a.1 _ e
  obtain ⟨rfl,rfl⟩ := z.model.op_inj.mp eq
  exact ⟨hi,hj⟩

theorem enumerate (p : ℕₘ → ℕₘ → Prop)
    (e : ∀ i j : ℕₘ, z.ops.App f i.v j.v ↔ p i j)
    (c : Semi o (fun i => p (lo i) (hi i))) : EnumGraph o f :=
  c.change (fun _ => (e _ _).symm)

macro "compile_test" : tactic => `(tactic| repeat' first
  | with_reducible apply IU872.ZF.To823.Semi.all
  | with_reducible apply IU872.ZF.To823.Semi.ex
  | with_reducible apply IU872.ZF.To823.Semi.and
  | with_reducible apply IU872.ZF.To823.Semi.lt
  | with_reducible apply IU872.ZF.To823.Semi.eq
  | with_reducible apply IU872.ZF.To823.enum_app
  | with_reducible apply IU872.ZF.To823.shellC
  | with_reducible apply IU823FO.Computes.ident
  | with_reducible apply IU823FO.Computes.kon
  | with_reducible apply IU823FO.Computes.left
  | with_reducible apply IU823FO.Computes.right
  | with_reducible apply IU823FO.Computes.succ
  | with_reducible apply IU823FO.Computes.look
  | assumption)
end
end IU872.ZF.To823
