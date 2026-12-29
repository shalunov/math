import RR.ModelCount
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

namespace Path

variable {T : N M → Real M → Real M} {w : N M} {G H : M.obj}

def atTime (M : Model.{u}) (G : M.obj) (i : N M) := view M (read M G i.v)
theorem timeD {F : Γ → M.obj} {i : Γ → N M} (v : V A F) (d : Num A i) :
    RV A (fun t => atTime M (F t) (i t)) := RV.view (v.rd d.v)

theorem eqD {X Y : Γ → Real M} (a : RV A X) (b : RV A Y) :
    D A (fun t => X t = Y t) :=
  (a.v.eq b.v).congr fun _ => ⟨Real.ext,fun h => congrArg Real.v h⟩

def Traces (T : N M → Real M → Real M) (w n : N M) (x : Real M) (G : M.obj) :=
  atTime M G 0 = x ∧ ∀ i, i < n →
    atTime M G (S i) = T (look w i) (atTime M G i)

theorem tracesD (d : FamilyD M T) {W L : Γ → N M} {X : Γ → Real M} {F : Γ → M.obj}
    (a : Num A W) (b : Num A L) (c : RV A X) (v : V A F) :
    D A (fun t => Traces T (W t) (L t) (X t) (F t)) := by
  apply D.and (eqD (timeD v (Num.const 0)) c)
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt b.up).imp (eqD (timeD v.up i.s) (d (a.up.look i) (timeD v.up i)))

theorem Traces.restrict (t : Traces T w n x G) (h : m ≤ n) : Traces T w m x G :=
  ⟨t.1,fun i e => t.2 i (tll e h)⟩

theorem Traces.extend (t : Traces T w n x G) : ∃ H, Traces T w (S n) x H := by
  let a := T (look w n) (atTime M G n)
  let z := Num.norm (V.root M)
  obtain ⟨H,r⟩ := seq_exists M (f:=fun i => if i = S n then a.v else read M G i.v)
    (V.ite (z.eq (Num.const _)) (V.const _) ((V.const _).rd z.v))
  have p (j : N M) (q : j ≤ n) : atTime M H j = atTime M G j := by
    rw [atTime,r,ite_eq_right (ne_of_lt (ltS.mpr q)),atTime]
  refine ⟨H,(p _ (zle _)).trans t.1,fun i h => ?_⟩
  rw [p _ (ltS.mp h)]
  rcases ltS.mp h with rfl|v
  · rw [atTime,r,ite_eq_left rfl,view_eq]
  exact (p _ (Sle.mpr v)).trans (t.2 _ v)

theorem exists_trace (d : FamilyD M T) (w n : N M) (x : Real M) :
    ∃ G, Traces T w n x G := by
  apply D.ind (r:=fun k => ∃ G, Traces T w k x G) _ _ (fun _ ⟨_,q⟩ => q.extend) n
  · apply D.ex
    exact tracesD d (Num.const _) (Num.norm (V.root M)).up (RV.const _) (V.last _)
  obtain ⟨G,p⟩ := seq_exists M (f:=fun _ => x.v) (V.const _)
  exact ⟨G,by rw [atTime,p,view_eq],fun i v => (lt0 i v).elim⟩

theorem Traces.unique (t : Traces T w n x G) (r : Traces T w n x H) :
    atTime M G n = atTime M H n := by
  apply D.ind (r:=fun i => i ≤ n → atTime M G i = atTime M H i) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const n)).imp (eqD (timeD (V.const _) j) (timeD (V.const _) j))
  · exact fun _ => t.1.trans r.1.symm
  intro j ih a
  rw [t.2 j (Sle.mp a),r.2 j (Sle.mp a),ih (le_of_lt (Sle.mp a))]

end Path

end Listing
end RR.Internal
