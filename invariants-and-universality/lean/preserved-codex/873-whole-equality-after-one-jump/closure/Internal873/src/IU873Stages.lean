import IU873Jump
/-! Input-local oracle use and uniform, bounded halting tests. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


theorem lo_le (n : N M) : lo n ≤ n := by
  rcases (pick_iff 0 (fun i => ∃ j, cp i j = n) (lo n)).mp rfl with ⟨⟨j,h⟩,_⟩|⟨h,_⟩
  · exact ll (cpL _ _) (.inl h)
  exact ll (.inl h) (zle _)

theorem hi_le (n : N M) : hi n ≤ n := by
  rcases (pick_iff 0 (fun j => ∃ i, cp i j = n) (hi n)).mp rfl with ⟨⟨i,h⟩,_⟩|⟨h,_⟩
  · exact ll (cpR _ _) (.inl h)
  exact ll (.inl h) (zle _)

theorem look_le (w j : N M) : look w j ≤ w := by
  have h (n : N M) : pop (hi w) n ≤ w := by
    apply D.ind (r:=fun i => pop (hi w) i ≤ w) _ _ _ n
    · unfold pop;fx
    · rw [pop,iter_zero _ (s:=fun _ t => hi t) (fun _ u => u.hi)];exact hi_le _
    intro i p
    rw [pop,iter_succ _ (s:=fun _ t => hi t) (fun _ u => u.hi)]
    exact ll (hi_le _) p
  exact ll (lo_le _) (h _)

def byTime (z : Real M) (e n : N M) :=
  ∃ w, w < n ∧ Witness (bit z) e w

theorem byTimeD (h : RV A x) (u : Num A i) (b : Num A j) :
    D A fun t => byTime (x t) (i t) (j t) := by
  apply D.exN
  let w := Num.norm (V.last A)
  exact (w.lt b.up).and (witnessD h.up u.up w)

theorem byTimeL (e n : N M) : Local n (fun z => byTime z e n) := by
  rintro a b d ⟨w,l,t⟩
  refine ⟨w,l,t.1,?_,t.2.2⟩
  intro i v j u
  have eq := d j (trans (tll u (ll (lo_le _) (ll (look_le _ _) (hi_le _)))) l)
  have r := t.2.1 i v j u
  unfold line at r ⊢
  rwa [eq] at r

def approx (b : Real M) (e n : N M) (s : Real M) := byTime (join b s) e n

theorem approxD (b : Real M) (e : N M) : ChoiceDef M (approx b e) :=
  fun i r => byTimeD (IU881.joinV (RV.const b) r) (Num.const e) i

theorem approxL (b : Real M) (e n : N M) : Local n (approx b e n) := by
  intro x y d
  apply byTimeL
  intro j h
  rcases parity j with ⟨k,rfl|rfl⟩
  · exact (join_spec b x k).1.trans (join_spec b y k).1.symm
  have l := llt (leP k k) (trans (next _) h)
  exact (join_spec b x k).2.trans ((d _ l).trans (join_spec b y k).2.symm)

theorem approx_mono (b : Real M) (e : N M) {n m : N M} (l : n ≤ m) (s : Real M) :
    approx b e n s → approx b e m s :=
  fun ⟨w,r,t⟩ => ⟨w,tll r l,t⟩

theorem approx_union (b s : Real M) (e : N M) :
    bit (jump (join b s)) e = 1 ↔ ∃ n, approx b e n s := by
  rw [jump_bit]
  exact ⟨fun ⟨w,h⟩ => ⟨_,w,next w,h⟩,fun ⟨_,w,_,h⟩ => ⟨w,h⟩⟩

def Query (o : Fn M) (q : N M → Fn M) :=
  Computes o (fun i => q (lo i) (hi i))

variable {q : N M → Fn M}

theorem Query.call (h : Query o q) (u : Computes o a) (v : Computes o b) :
    Computes o (fun t => q (a t) (b t)) :=
  (Computes.ap h (u.pair v)).cong fun t => by rw [lo_cp,hi_cp]

theorem Query.up (h : Query o q) : Query o (fun i => q (lo i)) :=
  h.call Computes.ident.left.left Computes.ident.right

theorem query_line (ho : Query o q) (u : Computes o a) (h : Computes o b) (v : Computes o c)
    (w : Computes o d) (l : Computes o e) :
    Check o (fun z => line (q z) (a z) (b z) (c z) (d z) (e z)) := by
  have read := ho.call Computes.ident w
  have find := check_find u v.right w l
  have bin := check_binary u h v.left v.right.left v.right.right w l
  unfold line
  dsimp only
  unfold unary select avail tag
  chk873

theorem query_valid (ho : Query o q) (u : Computes o a) (h : Computes o b) (v : Computes o c) :
    Check o (fun z => Valid (q z) (a z) (b z) (c z)) := by
  let r := h.ap Computes.ident.left.left
  let p := u.ap Computes.ident.left.left
  let j := h.ap Computes.ident.left
  unfold Valid tag
  apply Check.all v
  apply Check.all (j.look Computes.ident.right).left
  exact query_line ho.up.up r Computes.ident.left.right (p.look Computes.ident.left.right)
    Computes.ident.right ((r.look Computes.ident.left.right).look Computes.ident.right)

theorem query_time {r : N M → Real M} (ho : Query o (fun t => bit (r t)))
    (u : Computes o a) (v : Computes o b) :
    Check o (fun z => byTime (r z) (a z) (b z)) := by
  apply Check.bex (R:=fun z w => Witness (bit (r z)) (a z) w) v
  let m := u.ap Computes.ident.left
  let k : Computes o hi := Computes.ident.right
  have h := query_valid ho.up m.left.left k.right m.left.left.left
  unfold Witness avail tag
  dsimp only
  chk873

theorem query_join {r : N M → Real M} (b : Real M)
    (h : Query o (fun t => bit (r t))) (z : Computes o (bit b)) :
    Query o (fun t => bit (join b (r t))) := by
  let u := (compDiv o).ap Computes.ident.right
  apply (u.right.ifz (z.ap u.left) (h.call Computes.ident.left u.left)).cong
  intro t
  rcases parity (hi t) with ⟨j,l|l⟩
  · rw [l,div_even,lo_cp,hi_cp,ite_eq_left rfl]
    exact (join_spec _ _ _).1.symm
  rw [l,div_odd,lo_cp,hi_cp,ite_eq_right nz]
  exact (join_spec _ _ _).2.symm

theorem query_word (h : Computes o a) : Query o (fun t => bit (unword (a t))) := by
  apply (((h.ap Computes.ident.left).look Computes.ident.right).bool).cong
  intro i
  have t : Inside (fun j => look (a (lo i)) j) := graph_exists (by fw)
  exact (t.bit_tape _).symm

end IU873.Machine
