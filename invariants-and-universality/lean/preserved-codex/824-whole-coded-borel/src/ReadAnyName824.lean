import ReadAnyFilter824
import IU11121Embedding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
namespace Brief824.Degree.ReadAny
open Relative
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : Relative.choice V.toSets)

def probe (V : ZFCModel.{0}) (graph : Bool) (i one : V.obj) :=
  if graph then V.ordered i one else i

def query (V : ZFCModel.{0}) (graph : Bool) (C E τ one i p : V.obj) :=
  ∃ k, k = probe V graph i one ∧
    ∃ a, Checked V C k a ∧ Belongs V E p a τ

theorem dProbe (V : ZFCModel.{0}) (graph : Bool) (k i one : Nat) :
    V.D (fun s => s k = probe V graph (s i) (s one)) := by
  cases graph
  · exact D.equal V k i
  · exact D.orderedEq V k i one

theorem dQuery (V : ZFCModel.{0}) (graph : Bool) (C E τ one i p : Nat) :
    V.D (fun s => query V graph (s C) (s E) (s τ) (s one) (s i) (s p)) := by
  unfold query
  apply D.some
  apply D.both (dProbe V graph 0 (i+1) (one+1))
  apply D.some
  exact (dChecked V (C+2) 1 0).both (dBelongs V (E+2) (p+2) 0 (τ+2))

variable (A : Presentation (coinOrder (V:=V) h z))
theorem query_iff {p : V.obj} (v : ((coinOrder (V:=V) h z)).valid p) (graph : Bool) (τ i : V.obj) :
    query V graph A.carrier A.edges τ V.one i p ↔
      ∃ a, Checked V A.carrier (probe V graph i V.one) a ∧ InName (coinOrder (V:=V) h z) p a τ := by
  unfold query
  rw [exists_eq_left]
  refine exists_congr fun a => and_congr Iff.rfl ?_
  exact exists_congr fun _ => and_congr (IU11121.Extension.reads_iff A) (IU11121.Extension.match_iff A v)

/-- Every name supplies one membership table in the ground. The very
same table works for every generic filter on this order. -/
theorem name_events (graph : Bool) (τ : V.obj) :
    ∃ Y, events V.toSets Y ∧ ∀ {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G), ∀ i, nat V.toSets i →
      (g.mem (check A g (probe V graph i V.one)) (g.name τ) ↔ V.app Y i ∈ G) := by
  obtain ⟨R,m⟩ := V.relate V.omega A.carrier
    (push A.carrier (push A.edges (push τ (V.env V.one))))
    (fun s => query V graph (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (dQuery V graph 5 6 7 8 0 1)
  change V.Rel V.omega A.carrier R (query V graph A.carrier A.edges τ V.one) at m
  have test {i p} (ni : nat V.toSets i) (v : ((coinOrder (V:=V) h z)).valid p) :
      V.atPair R i p ↔ ∃ a, Checked V A.carrier (probe V graph i V.one) a ∧ InName (coinOrder (V:=V) h z) p a τ :=
    (m.2 _ _ ni ((A.valid p).mpr v)).trans (query_iff h z A v graph τ i)
  have mono (i) (ni : nat V.toSets i) (p r) (l : Refines (coinOrder (V:=V) h z) r p) (u : V.atPair R i p) :
      V.atPair R i r := by
    obtain ⟨a,e,b⟩ := (test ni l.2.1).mp u
    exact (test ni l.1).mpr ⟨a,e,b.mono l⟩
  obtain ⟨Y,e,t⟩ := read_rows h z A.valid mono
  refine ⟨Y,e,?_⟩
  intro G g i ni
  refine Iff.trans ?_ (t g _ ni)
  constructor
  · intro u
    obtain ⟨a,b⟩ := labels_total V A.carrier (probe V graph i V.one)
    rw [check_eq A g b] at u
    change Member (coinOrder (V:=V) h z) G a τ at u
    obtain ⟨p,v,d⟩ := u
    exact ⟨p,v,(test ni (g.valid p v)).mpr ⟨a,b,d⟩⟩
  · rintro ⟨p,v,d⟩
    obtain ⟨a,b,u⟩ := (test ni (g.valid p v)).mp d
    rw [check_eq A g b]
    exact (show Member (coinOrder (V:=V) h z) G a τ from ⟨p,v,u⟩)

theorem any_events {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G) (graph : Bool) (x : g.Domain) :
    ∃ Y, events V.toSets Y ∧ ∀ i, nat V.toSets i →
      (g.mem (check A g (probe V graph i V.one)) x ↔ V.app Y i ∈ G) := by
  obtain ⟨τ,rfl⟩ := as_name g x
  obtain ⟨Y,m,t⟩ := name_events h z A graph τ
  exact ⟨Y,m,t g⟩

end Brief824.Degree.ReadAny
