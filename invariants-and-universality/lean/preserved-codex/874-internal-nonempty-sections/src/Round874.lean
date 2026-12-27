import PairTape874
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

def cut (first : Bool) (n : N B) := if first then ev n else S (ev n)
def clockKey (first : Bool) (a b : Fn B) (n : N B) :=
  if first then cp n (history a b n) else cp (cp n (history a b n)) (a n)

def segment (p : Fn B) (n : N B) := pick B.empty (Address.Seg p n)
theorem segment_d {p : Γ → Fn B} {n : Γ → N B} (a : FnV A p) (b : Num A n) :
    V A (fun t => segment (p t) (n t)) := by
  apply V.pick (r:=fun t => Address.Seg (p t) (n t)) (V.const _)
  unfold Address.Seg
  apply D.all; apply D.iff; · fd
  apply D.exN; apply D.and
  · exact (Num.norm (V.last _)).lt b.up.up.up
  · apply V.eq; · fd
    apply V.ord; · fd
    exact (a.up.up.up.call (Num.norm (V.last _))).v

theorem segment_spec (hp : Inside p) (n : N B) : Address.Seg p n (segment p n) := by
  obtain ⟨x,g⟩ := Address.exists_seg hp n
  unfold segment
  rw [pick_spec g (fun _ h => h.agree g (fun _ _ => rfl))]
  exact g

def roundAt (first : Bool) (p q : Fn B) (n : N B) :=
  segment (weave p q) (cut first n)
def keyY (first : Bool) (s : B.obj) (k y : N B) :=
  ∃ a b : B.obj, ∃ n : N B, clockKey first (val B a) (val B b) n = k ∧
    asN B (read B s (roundAt first (val B a) (val B b) n)) = y
def reply (first : Bool) (s : B.obj) : Fn B := fun i => pick 0 (keyY first s i)

theorem reply_in (first : Bool) (s : B.obj) : Inside (reply (B:=B) first s) := by
  apply graph_exists
  unfold reply
  apply Num.pick
  unfold keyY
  apply D.ex; apply D.ex; apply D.exN; apply D.and
  · cases first <;> simp only [clockKey,Bool.false_eq_true,ite_true,ite_false] <;> fpure
  · apply Num.eq
    · apply Num.norm
      apply V.rd (V.const _)
      apply segment_d
      · apply weave_d <;> fpure
      · cases first <;> simp only [cut,Bool.false_eq_true,ite_true,ite_false,ev] <;> fpure
    · fpure

theorem ev_below {i j : N B} (h : ev i < ev j) : i < j :=
  (split_lt i j).resolve_right fun l => nlt (ll (monoL j l) (monoR i l)) h

theorem history_unique {a b : Fn B} {j : N B} (hp : Inside p) (hq : Inside q)
    (ha : Inside a) (hb : Inside b) (first : Bool)
    (k : clockKey first p q n = clockKey first a b j) :
    roundAt first p q n = roundAt first a b j := by
  have e : n = j ∧ history p q n = history a b j ∧ (first = false → p n = a j) := by
    cases first
    · obtain ⟨u,v⟩ := cp_inj (show cp (cp n (history p q n)) (p n) =
        cp (cp j (history a b j)) (a j) from k)
      exact ⟨(cp_inj u).1,(cp_inj u).2,fun _ => v⟩
    · obtain ⟨u,v⟩ := cp_inj (show cp n (history p q n) = cp j (history a b j) from k)
      exact ⟨u,v,by intro h; contradiction⟩
  obtain ⟨rfl,h,g⟩ := e
  have eq := (history_exact hp hq ha hb n).mp h
  apply (segment_spec (weave_in hp hq) (cut first n)).agree
    (segment_spec (weave_in ha hb) (cut first n))
  intro i l
  have le : i < ev n ∨ i = ev n ∧ first = false := by
    cases first
    · exact (ltS.mp (show i < S (ev n) from l)).elim (fun a => .inr ⟨a,rfl⟩) Or.inl
    · exact .inl l
  rcases le with s|⟨rfl,t⟩
  · rcases parity i with ⟨d,rfl|rfl⟩
    · rw [weave_even,weave_even,(eq _ (ev_below s)).1]
    · rw [weave_odd,weave_odd,(eq _ (ev_below (trans (next _) s))).2]
  · rw [weave_even,weave_even,g t]

#print axioms reply_in
#print axioms history_unique
end IU874.Link
