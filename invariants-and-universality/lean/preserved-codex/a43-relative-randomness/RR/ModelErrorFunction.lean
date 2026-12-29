import RR.ModelErrorTrace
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

namespace Trial
variable {A' : Moves M} {G : Real M → Prop} {H R : M.obj}
variable {X : Γ → Real M} {I : Γ → N M}

theorem tracked_exists (a : Moves M) (g : Region M G) (n : N M) :
    ∃ H, Tracked a G n H := by
  apply D.ind (r:=fun j => ∃ H, Tracked a G j H) _ _ (fun _ ⟨_,h⟩ => h.extend g) n
  · apply D.ex
    exact trackedD a g (Num.norm (V.root M)).up (V.last _)
  obtain ⟨C,e⟩ := scalar_code (seedD g)
  obtain ⟨R,h⟩ := seq_exists M (f:=fun _ => C) (V.const _)
  exact ⟨R,fun x => by rw [ledger,h,e],fun i t => (lt0 _ t).elim⟩

theorem Tracked.unique (u : Tracked A' G n H) (v : Tracked A' G n R) :
    ledger M H n = ledger M R n := by
  funext x
  apply D.ind (r:=fun i => i ≤ n → ∀ x, ledger M H i x = ledger M R i x) _ _ _ n (refl _) x
  · let i := Num.norm (V.root M)
    apply D.imp (i.le (Num.const _))
    apply allR
    let y := RV.view (V.last (base M))
    exact (atD (V.const _) i.up y).eq (atD (V.const _) i.up y)
  · exact fun _ x => (u.1 x).trans (v.1 x).symm
  intro i ih a x
  have e : ledger M H i = ledger M R i := funext (ih (le_of_lt (Sle.mp a)))
  rw [u.2 _ (Sle.mp a),v.2 _ (Sle.mp a),e]

def err (a : Moves M) (G : Real M → Prop) (n : N M) (x : Real M) :=
  pick 0 (fun j => ∃ H, Tracked a G n H ∧ j = ledger M H n x)

theorem errD (a : Moves M) (g : Region M G) (n : Num A I) (x : RV A X) :
    Num A (fun t => err a G (I t) (X t)) := by
  apply Num.pick
  apply D.ex
  let h := V.last A.up
  exact (trackedD a g n.up.up h).and
    ((Num.norm (V.last A)).up.eq (atD h n.up.up x.up.up))

theorem Tracked.eval (u : Tracked A' G n H) : err A' G n = ledger M H n := by
  funext x
  apply pick_spec (p:=fun j => ∃ H, Tracked A' G n H ∧ j = ledger M H n x)
  · exact ⟨H,u,rfl⟩
  rintro _ ⟨R,v,rfl⟩
  exact congrFun (v.unique u) _

theorem err0 (a : Moves M) (g : Region M G) (x : Real M) : err a G 0 x = seed G x := by
  obtain ⟨H,u⟩ := tracked_exists a g 0
  rw [u.eval,u.1]

theorem errS (a : Moves M) (g : Region M G) (n : N M) (x : Real M) :
    err a G (S n) x = flow a G (err a G n) x := by
  obtain ⟨H,u⟩ := tracked_exists a g (S n)
  rw [u.eval,u.2 _ (next _),(u.restrict (le_of_lt (next n))).eval]

theorem err_inside (a : Moves M) (g : Region M G) (n : N M) (x : Real M) :
    Inside (fun i => err a G n (a.T i x)) :=
  graph_exists (errD a g (Num.const _) (a.stepD (Num.norm (V.root M)) (RV.const _)))

theorem err_good (a : Moves M) (g : Region M G) (n : N M) (h : G x) :
    err a G n x = 0 := by
  rcases casesN n with rfl|⟨j,rfl⟩
  · rw [err0 a g,seed,ite_eq_left h]
  rw [errS a g,flow,ite_eq_left h]

end Trial

end Shift
end Lottery
end Listing
end RR.Internal
