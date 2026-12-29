import RR.ModelList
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

def applyAt (p : Op M) (i : N M) (x : Real M) :=
  tape (fun k => bit (run p x) (cp i k))

theorem apply_bit (p : Op M) (i : N M) (x : Real M) (k : N M) :
    bit (applyAt p i x) k = bit (run p x) (cp i k) := by
  have h : Inside (fun k => bit (run p x) (cp i k)) :=
    graph_exists (bitD (RV.const _) ((Num.const _).cp (Num.norm (V.root M))))
  rw [applyAt,h.bit_tape,bit_bool]

theorem applyD (p : Op M) {X : Γ → Real M} {l : Γ → N M}
    (a : Num A l) (b : RV A X) : RV A (fun z => applyAt p (l z) (X z)) :=
  FnV.tape (bitD (runD p b).up (a.up.cp (Num.norm (V.last _))))

def column (p : Op M) (i : N M) : Op M :=
  let h := fun v => cp (cp i (lo v)) (hi v)
  have u : Computes (Null M) h := ((kon _).pair ident.left).pair ident.right
  ⟨fun v => p.live (h v),fun v => p.need (h v),p.test.pre u,p.asks.ap u⟩

theorem column_eq (p : Op M) (i : N M) (x : Real M) :
    run (column p i) x = applyAt p i x := by
  apply Real.by_mem
  intro j
  rw [← bit_one,← bit_one,apply_bit,run_spec,run_spec]
  simp only [Hits,Fires,column,lo_cp,hi_cp]

def needs (w : N M) := tab (lo w) (fun j => cp j (bit (sample w) j))

theorem needs_pc (d : Computes (Null M) a) :
    Computes (Null M) (fun i => needs (a i)) :=
  Computes.tab (r:=fun i j => cp j (bit (sample (a i)) j)) d.left
    (ident.right.pair (samplePC (d.ap ident.left) ident.right))

theorem needs_iff (w : N M) (x : Real M) :
    Shows (needs w) (graph x) ↔ Agree x (sample w) (lo w) := by
  have d : Inside (fun j => cp j (bit (sample w) j)) := graph_exists
    ((Num.norm (V.root M)).cp (bitD (RV.const _) (Num.norm (V.root M))))
  unfold Shows Agree needs
  rw [lo_tab]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro l
  rw [look_tab d l,graph_pair]

theorem level_sample (w : N M) (x : Real M) (h : Shows (needs w) (graph x)) :
    Agree x (sample w) (lo w) := (needs_iff _ _).mp h

theorem level_real (n : N M) (x : Real M) : Shows (needs (Cyl x n)) (graph x) := by
  rw [needs_iff,Cyl,lo_tab]
  exact agreeCyl (sample_mem _)

end Listing
end RR.Internal
