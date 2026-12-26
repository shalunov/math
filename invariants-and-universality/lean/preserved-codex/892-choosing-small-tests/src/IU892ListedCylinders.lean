import IU892RelativeContinuity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S Num FnV V)
open IU821FO (pow pow_pos Cyl)
universe u
variable {X : Type u} [L.Structure X] {w mu c k d f x y a b l : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

def Listed (u : X) (i v : N B) := ∃ j, j < i ∧ IU823FO.val B u j = v

def ListedAt (f u : X) (n i : N B) (x : X) :=
  Listed Z hw u i (Cyl (bits Z hw (IU823FO.read B f x)) n)

theorem listedD (f u : X) (n : N B) : Family B (ListedAt Z hw f u n) := by
  intro Γ A i x hi hx
  unfold ListedAt Listed
  apply IU823FO.D.exN
  let j := Num.norm (V.last A)
  have g := (V.const f).rd hx
  exact (j.lt hi.up).and ((Num.val (V.const u) j).eq
    (IU821FO.cylD (FnV.rd g.up).tape (Num.const n)))

theorem listed_graph (h : MapTo f d c) (u : X) (n : N B) :
    ∃ g, Graph g w ∧ ∀ i : N B, ∀ a, Get g i.v a → Part Z hw f d a n (Listed Z hw u i) := by
  obtain ⟨g,hg,q⟩ := row_graph Z hw (P:=ListedAt Z hw f u n) (listedD Z hw f u n) d
  refine ⟨g,hg,fun i a t => ⟨fun x m => ((q i a t x).mp m).1,fun x y e => ?_⟩⟩
  refine (q i a t x).trans ?_
  rw [and_iff_right (h.1.domain e)]
  exact congrArg (fun z => Listed Z hw u i (Cyl (bits Z hw z) n)) (read_get Z hw h e) |>.to_iff

include hc hm in
theorem listed_step (ck : Closed k c w) (atom : NoPointMass mu k c w) (fine : Fine mu k w)
    (H : Distribution Z hw mu c k d f) {u : X} {i n : N B}
    (pa : Part Z hw f d a n (Listed Z hw u i))
    (pb : Part Z hw f d b n (Listed Z hw u (S i)))
    (r : ¬ PositiveAt mu a i.v (pow n).v) :
    ¬ PositiveAt mu b (S i).v (pow n).v := by
  obtain ⟨s,ds⟩ := Z.diff b a
  have ab := part_borel Z hw hc hm ck H pa
  have bb := part_borel Z hw hc hm ck H pb
  have j : JoinSet b a s := by
    intro z
    rw [ds z]
    constructor
    · intro zb
      exact (Classical.em (z ∈ₘ a)).imp_right (fun t => ⟨zb,t⟩)
    rintro (za|h)
    · obtain ⟨v,g⟩ := H.graph.total (pa.1 z za)
      obtain ⟨p,lt,m⟩ := (pa.2 _ _ g).mp za
      exact (pb.2 _ _ g).mpr ⟨p,IU823FO.trans lt (IU823FO.next i),m⟩
    exact h.1
  have bound := digit_bound Z hw hc hm ck atom fine H n (IU823FO.val B u i)
    (bb.relative_diff Z ab ds) (by
      intro z zs
      obtain ⟨zb,za⟩ := (ds _).mp zs
      obtain ⟨v,g⟩ := H.graph.total (pb.1 z zb)
      obtain ⟨p,lt,m⟩ := (pb.2 _ _ g).mp zb
      rcases IU823FO.ltS.mp lt with rfl|l
      · exact ⟨_,g,m.symm⟩
      exact (za ((pa.2 _ _ g).mpr ⟨p,l,m⟩)).elim)
  have t := sum_bound Z hw hm ab (bb.relative_diff Z ab ds)
    (fun z za zs => ((ds z).mp zs).2 za) j i 1 (pow n) r bound
  rw [plus_one Z hw] at t
  exact t

#print axioms listed_graph
#print axioms listed_step
end IU892Transfer
