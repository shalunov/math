import RR.ModelContract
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

theorem showsD {p : Γ → N M} {X : Γ → Real M} (u : Num A p) (v : RV A X) :
    D A (fun t => Shows (p t) (X t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt u.up.lo).imp ((bitD v.up (u.up.look j)).eq (Num.const 1))

theorem firesD (p : Op M) {X : Γ → Real M} {l t : Γ → N M}
    (v : RV A X) (a : Num A l) (b : Num A t) :
    D A (fun z => Fires p (X z) (l z) (t z)) :=
  (p.test.localPred (a.cp b)).and (showsD ((FnV.fixed p.asks.1).call (a.cp b)) v)

theorem hitsD (p : Op M) {X : Γ → Real M} {l : Γ → N M}
    (v : RV A X) (a : Num A l) : D A (fun z => Hits p (X z) (l z)) := by
  apply D.exN
  exact firesD p v.up a.up (Num.norm (V.last A))

theorem runD (p : Op M) {X : Γ → Real M} (v : RV A X) :
    RV A (fun z => run p (X z)) :=
  FnV.tape (Num.cond (hitsD p v.up (Num.norm (V.last _))) (Num.const _) (Num.const _))

theorem run_spec (p : Op M) (x : Real M) (i : N M) :
    bit (run p x) i = 1 ↔ Hits p x i := by
  have d : Inside (fun i => if Hits p x i then (1 : N M) else 0) :=
    graph_exists (Num.cond (hitsD p (RV.const _) (Num.norm (V.root M))) (Num.const _) (Num.const _))
  by_cases h : Hits p x i <;> simp only [run,d.bit_tape,h,ite_true,ite_false,b0,b1,
    Ne.symm nz]

theorem graphD {X : Γ → Real M} (v : RV A X) : RV A (fun z => graph (X z)) := by
  apply FnV.tape
  let j := Num.norm (V.last A)
  exact Num.cond ((bitD v.up j.lo).eq j.hi) (Num.const _) (Num.const _)

theorem graph_spec (x : Real M) (i : N M) :
    bit (graph x) i = 1 ↔ bit x (lo i) = hi i := by
  let j := Num.norm (V.root M)
  have d : Inside (codeFn (bit x)) :=
    graph_exists (Num.cond ((bitD (RV.const x) j.lo).eq j.hi) (Num.const _) (Num.const _))
  by_cases h : bit x (lo i) = hi i <;> simp only [graph,code,d.bit_tape,codeFn,h,ite_true,
    ite_false,b0,b1,Ne.symm nz]

theorem graph_pair (x : Real M) (i j : N M) :
    bit (graph x) (cp i j) = 1 ↔ bit x i = j := by rw [graph_spec,lo_cp,hi_cp]

theorem mono (p : Op M) (v : ∀ i, bit x i = 1 → bit y i = 1)
    (b : bit (run p x) i = 1) : bit (run p y) i = 1 := by
  obtain ⟨w,t,h⟩ := (run_spec _ _ _).mp b
  exact (run_spec _ _ _).mpr ⟨w,t,fun j l => v _ (h j l)⟩

end Listing
end RR.Internal
