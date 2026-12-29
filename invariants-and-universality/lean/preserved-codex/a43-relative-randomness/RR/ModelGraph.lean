import RR.ModelSelected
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

theorem lift {o : Fn M} (h : Computes (Null M) a) : Computes o a :=
  Computes.trans ((kon (0 : N M)).cong (fun i => (zero_bit M i).symm)) h

theorem graph_le (x : Real M) : TLe (graph x) x := by
  apply read_tape
  exact (Check.eq ((Computes.self (bitIn x)).ap ident.left) ident.right).congr
    fun i => (graph_spec x i).symm

theorem showsPC (q : TLe y x) (u : Computes (bit x) a) :
    Check (bit x) (fun z => Shows (a z) y) := by
  apply checkEvery _ u.left
  exact Check.eq (Computes.ap q ((u.ap ident.left).look ident.right)) (kon 1)

theorem firesPC (p : Op M) (q : TLe y x) (u : Computes (bit x) a) (v : Computes (bit x) b) :
    Check (bit x) (fun z => Fires p y (a z) (b z)) := by
  have t : Check (bit x) p.live := lift p.test
  exact (t.pre (u.pair v)).both (showsPC q ((lift p.asks).ap (u.pair v)))

/-- Search for a positive certificate of one of the graph values. The
search terminates by totality of the target graph, even in a nonstandard model. -/
theorem graph_read (h : Below (graph z) y) (q : TLe y x) : TLe z x := by
  obtain ⟨p,r⟩ := h
  have v (i j : N M) : bit z i = j ↔ ∃ w, Fires p y (cp i j) w := by
    rw [← graph_pair,← r,run_spec];rfl
  let P := fun i w => Fires p y (cp i (lo w)) (hi w)
  have g : Check (bit x) (fun u => P (lo u) (hi u)) :=
    firesPC p q (ident.left.pair ident.right.left) ident.right.right
  obtain ⟨f,l,w⟩ := choose_check (P:=P) g (by
    intro i
    obtain ⟨j,k⟩ := (v i _).mp rfl
    exact ⟨cp (bit z i) j,by simpa only [P,lo_cp,hi_cp] using k⟩)
  exact l.left.cong fun i => ((v i _).mpr ⟨_,w i⟩).symm

theorem graph_iff : Below (graph y) (graph x) ↔ TLe y x :=
  ⟨fun h => graph_read h (graph_le _),below_graph⟩

end Listing
end RR.Internal
