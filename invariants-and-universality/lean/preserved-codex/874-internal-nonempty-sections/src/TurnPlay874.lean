import Round874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

variable (z : ZF B.toSets) {s H : B.obj}

theorem reply_key (first : Bool) (s : B.obj) (hp : Inside p) (hq : Inside q) (n : N B) :
    reply first s (clockKey first p q n) = asN B (read B s (roundAt first p q n)) := by
  apply pick_spec
  · obtain ⟨a,rfl⟩ := hp.repr
    obtain ⟨b,rfl⟩ := hq.repr
    exact ⟨a,b,n,rfl,rfl⟩
  · rintro y ⟨a,b,j,e,rfl⟩
    rw [history_unique (fnVal B a) (fnVal B b) hp hq first e]

def player (B : Model.{u}) (first : Bool) := if first then B.empty else B.one

theorem index_of_turn (first : Bool) (i : N B) (e : player B first = (color i).v) :
    ∃ n, i = cut first n := by
  rcases parity i with ⟨j,rfl|rfl⟩
  · rw [color_even] at e
    cases first
    · exact False.elim (nz (N.ext (M:=B) e))
    · exact ⟨_,rfl⟩
  · rw [color_odd] at e
    cases first
    · exact ⟨_,rfl⟩
    · exact False.elim (nz (N.ext (M:=B) e.symm))

include z
theorem follows_turn (first : Bool) (hp : Inside p) (hq : Inside q)
    (hs : B.Map s H B.omega)
    (hH : ∀ t, B.mem t H ↔ ∃ n, B.mem n B.omega ∧ B.Map t n B.omega)
    (k : ∀ n, weave p q (cut first n) = reply first s (clockKey first p q n)) :
    ∀ i, B.mem i B.omega → turn B.toSets i (player B first) →
      ∀ v, B.Map v i B.omega → initial B.toSets v (graphOf (weave p q)) i →
        B.app (graphOf (weave p q)) i = B.app s v := by
  intro i hi h v vm e
  obtain ⟨j,u⟩ := index_of_turn first ⟨i,hi⟩ (turn_color z _ h)
  have eq := congrArg N.v u
  change i = (cut first j).v at eq
  subst i
  have g := segment_spec (weave_in hp hq) (cut first j)
  have hv := (hH v).mpr ⟨_,(cut first j).ok,vm⟩
  have d : roundAt first p q j = v := by
    apply z.mapext (seg_map z g) vm
    intro a ha
    let t : N B := ⟨a,z.omega_trans _ (cut first j).ok _ ha⟩
    exact (seg_app z g (i:=t) ha).trans
      ((graph_app z (weave_in hp hq).graph t).symm.trans (e a ha).symm)
  have r := k j
  rw [reply_key first s hp hq,d,on_map z hs hv] at r
  have f : asN B (B.app s v) = ⟨B.app s v,(hs.2 v hv).1⟩ := asN_v (M:=B) ⟨_,(hs.2 v hv).1⟩
  rw [f] at r
  exact (graph_app z (weave_in hp hq).graph _).trans (congrArg N.v r)

#print axioms follows_turn
end IU874.Link
