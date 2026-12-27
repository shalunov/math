import D8111Chain

/-! A countable tree of finite splitting systems yields the uniform
bound directly. Each step splits the oldest pending prefix and
extends a single common play prefix, recording feasibility there. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {p q : Plays M} {f g : Fn M} {r : Real M} {w : N M}
def mixed (p : Plays M) := fun i => cp (p.1.val i) (p.2.val i)
theorem mixed_in (p : Plays M) : Inside (mixed p) :=
  let n := Num.norm (V.root M)
  graph_exists (((FnV.fixed p.1.2).call n).cp ((FnV.fixed p.2.2).call n))
def unmix (u : Inside f) : Plays M :=
  (⟨leftSeq f,left_in u⟩,⟨rightSeq f,right_in u⟩)
def decoded (f : Fn M) := M.ordered (graphOf (leftSeq f)) (graphOf (rightSeq f))
theorem decodedD (h : FnV A t) : V A (fun z => decoded (t z)) :=
  (leftD h).graph.ord (rightD h).graph
theorem decode_mix (p : Plays M) : decoded (mixed p) = addr p := by
  have le : leftSeq (mixed p) = p.1.val := funext fun _ => lo_cp _ _
  have ri : rightSeq (mixed p) = p.2.val := funext fun _ => hi_cp _ _
  rw [decoded,le,ri]; rfl

def countQ (a : N M) := lo a
def trail (a : N M) := lo (hi a)
def slot (a i : N M) := look (hi (hi a)) i
def Fits (r : Real M) (s w : N M) :=
  lo w ≤ lo s ∧ ∃ g, Begins s (val M g) ∧ Feasible r (decoded (val M g)) w
def Next (r : Real M) (a b : N M) :=
  countQ b = S (countQ a) ∧ Extends (trail a) (trail b) ∧
  (∀ i, i < countQ a → slot b i = slot a (S i)) ∧
  Split (slot a 0) (slot b (countQ a)) (slot b (S (countQ a))) ∧
  Fits r (trail b) (slot a 0)
theorem slotD (u : Num A i) (d : Num A j) :
    Num A (fun z => slot (i z) (j z)) := u.hi.hi.look d
theorem fitsD (h : RV A x) (u : Num A i) (d : Num A j) :
    D A (fun z => Fits (x z) (i z) (j z)) := by
  apply D.and (d.lo.le u.lo)
  apply D.ex
  let f := FnV.rd (V.last A)
  exact (beginsD u.up f).and (feasibleD h.up (decodedD f) d.up)
theorem nextD (h : RV A x) (u : Num A i) (v : Num A j) :
    D A (fun z => Next (x z) (i z) (j z)) := by
  apply D.and (v.lo.eq u.lo.s)
  apply D.and (extendsD u.hi.lo v.hi.lo)
  apply D.and
  · apply D.allN
    let n := Num.norm (V.last A)
    exact (n.lt u.lo.up).imp ((slotD v.up n).eq (slotD u.up n.s))
  exact (splitD (slotD u (Num.const 0)) (slotD v u.lo) (slotD v u.lo.s)).and
    (fitsD h v.hi.lo (slotD u (Num.const 0)))

theorem fits_pass {s : N M} (d : Fits r s w) (h : Inside f) (u : Begins s f) :
    Feasible r (addr (unmix h)) w := by
  obtain ⟨l,g,b,a⟩ := d
  have t : Prefix (val M g) f (lo w) :=
    fun i e => (b i (tll e l)).symm.trans (u i (tll e l))
  have c : (plays M).near (unmix h) (unmix (fnVal M g)) (lo w) :=
    ⟨fun i e => congrArg lo (t i e).symm,fun i e => congrArg hi (t i e).symm⟩
  obtain ⟨y,G,v,z,q,m⟩ := a
  exact ⟨y,G,v,z,(((playBasis M).near _ _ _).mp c).trans q,m⟩

theorem advance_queue {a u v : N M} (b : Begins (trail a) (mixed p))
    (c : Feasible r (addr p) (slot a 0)) (d : Split (slot a 0) u v) :
    ∃ z, Next r a z ∧ Begins (trail z) (mixed p) ∧
      slot z (countQ a) = u ∧ slot z (S (countQ a)) = v := by
  let n := countQ a
  let m := plus (S (lo (trail a))) (lo (slot a 0))
  let W := tab m (mixed p)
  let f := fun i => if i < n then slot a (S i) else if i = n then u else v
  let k := Num.norm (V.root M)
  have hf : Inside f := graph_exists
    (Num.cond (k.lt (Num.const n)) (slotD (Num.const a) k.s)
      (Num.cond (k.eq (Num.const n)) (Num.const _) (Num.const _)))
  let z := cp (S n) (cp W (tab (S (S n)) f))
  have eq : countQ z = S (countQ a) := lo_cp _ _
  have s : trail z = W := by simp only [trail,z,lo_cp,hi_cp]
  have lookZ (i : N M) (t : i < S (S n)) : slot z i = f i := by
    unfold slot z; rw [hi_cp,hi_cp,look_tab hf t]
  have x : slot z n = u := by
    rw [lookZ n (trans (next _) (next _))]; unfold f; rw [ite_eq_right (ir n),ite_eq_left rfl]
  have y : slot z (S n) = v := by
    rw [lookZ _ (next _)]; unfold f; rw [ite_eq_right (nlt (le_of_lt (next _))),ite_eq_right (Ne.symm (ne_of_lt (next _)))]
  have h := mixed_in p
  have e : Begins (trail z) (mixed p) := s.symm ▸ own_tab h m
  have lt : lo (trail a) < lo (trail z) := by rw [s,lo_tab]; exact Sle.mp (leP _ _)
  refine ⟨z,⟨eq,⟨pre_of_begins b e (le_of_lt lt),lt⟩,?_,?_,?_⟩,e,x,y⟩
  · intro i l
    rw [lookZ _ (trans l (trans (next _) (next _)))]; unfold f; rw [ite_eq_left l]
  · rw [show countQ a = n from rfl,x,y]; exact d
  refine ⟨by rw [s,lo_tab]; exact leQ _ _,graphOf (mixed p),?_⟩
  rw [h.graph.fun_eq,decode_mix]
  exact ⟨e,c⟩

end IU8111DC
