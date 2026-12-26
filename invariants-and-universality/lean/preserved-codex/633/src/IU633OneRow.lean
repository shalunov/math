import IU633Blocks
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {G : M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def advance (G : M.obj) (n k : N M) := lo (block G n k)
def start (G : M.obj) := iter 0 (advance (M:=M) G)
theorem advanceStep (G : M.obj) : Step (advance (M:=M) G) :=
  fun i j => (blockDef G i j).lo

theorem startDef {i : Γ → N M} (G : M.obj) (h : Num A i) :
    Num A (fun a => start G (i a)) :=
  Num.iter (s:=fun _ => advance G) (Num.const _) h
    (advanceStep G (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem s0 (G : M.obj) : start G (0 : N M) = 0 := iter_zero _ (advanceStep _)
theorem ssuc (G : M.obj) (n : N M) : start G (S n) = lo (block G n (start G n)) :=
  iter_succ _ (advanceStep _) _
theorem growS (d : DenseCode M G) (n : N M) : start G n < start G (S n) := by
  rw [ssuc]; exact (fits d _ _).1.1
theorem bound (d : DenseCode M G) (n : N M) : n ≤ start G n := by
  apply D.ind (r:=fun i => i ≤ start G i) _ (zle _) _ n
  · apply Num.le <;> first | apply startDef; fo | fo
  · exact fun j h => Sle.mpr (llt h (growS d j))
theorem mono (d : DenseCode M G) {j k : N M} (e : j ≤ k) : start G j ≤ start G k := by
  apply D.ind (r:=fun i => j ≤ i → start G j ≤ start G i) _ _ _ k e
  · apply D.imp; · fo
    apply Num.le <;> first | apply startDef; fo | fo
  · intro h; rw [anti h (zle _ )]; exact refl _
  · intro i ih h
    rcases h with rfl|t
    · exact refl _
    · exact .inr (llt (ih (ltS.mp t)) (growS d i))

def part (G : M.obj) (i : N M) := pick 0 (Smallest (fun j => i < start G (S j)))
theorem partDef {i : Γ → N M} (G : M.obj) (h : Num A i) :
    Num A (fun a => part G (i a)) := by
  unfold part
  apply Num.pick
  unfold Smallest
  repeat' first | with_reducible apply startDef | fo1

theorem interval (d : DenseCode M G) (i : N M) :
    start G (part G i) ≤ i ∧ i < start G (S (part G i)) := by
  obtain ⟨j,h⟩ := least (P:=fun j => i < start G (S j))
    (by apply Num.lt (Num.const _); apply startDef; fo) ⟨i,tll (next i) (bound d _)⟩
  rw [part,pick_spec h (fun _ a => a.eq h)]
  refine ⟨?_,h.1⟩
  rcases casesN j with rfl | ⟨a,rfl⟩
  · rw [s0]; exact zle _
  · exact (total _ _).resolve_right (h.2 a (next a))

theorem pin (d : DenseCode M G) {n i : N M}
    (l : start G n ≤ i) (u : i < start G (S n)) : part G i = n := by
  obtain ⟨a,b⟩ := interval d i
  exact anti ((total _ _).resolve_right fun e => nlt (ll (mono d (Sle.mpr e)) a) u)
    ((total _ _).resolve_right fun e => nlt (ll (mono d (Sle.mpr e)) l) b)

def out (G : M.obj) (x : Real M) (i : N M) :=
  let n := part G i
  if i = start G n then bit x n else look (block G n (start G n)) i
def send (G : M.obj) (x : Real M) := tape (out G x)

theorem outDef {x : Γ → Real M} (G : M.obj) (hx : RV A x) :
    FnV A (fun a => out G (x a)) := by
  unfold FnV out
  apply Num.cond
  · apply Num.eq (Num.norm (V.last _)); exact startDef _ (partDef _ (Num.norm (V.last _)))
  · exact hx.up.bit.call (partDef G (Num.norm (V.last _)))
  · apply Num.look _ (Num.norm (V.last _))
    exact blockDef G (partDef G (Num.norm (V.last _)))
      (startDef G (partDef G (Num.norm (V.last _))))

theorem outIn (G : M.obj) (x : Real M) : Inside (out G x) :=
  (outDef G (RV.const (A:=base M) x)).internal M.empty

theorem mark (d : DenseCode M G) (x : Real M) (n : N M) :
    bit (send G x) (start G n) = bit x n := by
  rw [send,(outIn G x).bit_tape]
  unfold out
  simp [pin d (refl _) (growS d n)]

def E0 (x y : Real M) := ∃ n, ∀ i, n ≤ i → bit x i = bit y i
theorem reduction (d : DenseCode M G) (x y : Real M) :
    E0 (send G x) (send G y) ↔ E0 x y := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n, fun i hi => (mark d x i).symm.trans
      ((h _ (ll hi (bound d i))).trans (mark d y i))⟩
  · rintro ⟨n,h⟩
    refine ⟨start G n, fun i hi => ?_⟩
    have e : n ≤ part G i := (total _ _).resolve_right fun h' =>
      nlt (ll (mono d (Sle.mpr h')) hi) (interval d i).2
    rw [send,send,(outIn G x).bit_tape,(outIn G y).bit_tape]
    unfold out
    simp only [h _ e]

def passes (G : M.obj) (x : Real M) :=
  ∀ n : N M, ∃ k, Hit G n (tab k (bit x))

theorem pass (d : DenseCode M G) (x : Real M) : passes G (send G x) := by
  intro n
  let w := block G n (start G n)
  have hw : lo w = start G (S n) := (ssuc G n).symm
  refine ⟨lo w, (fits d n (start G n)).1.2.2 _ ?_ ?_⟩
  · intro i hi
    rw [lo_tab] at hi
    rw [look_tab (bitIn _) hi]
    unfold bit
    split
    · exact .inr rfl
    · exact .inl rfl
  · refine ⟨by rw [lo_tab]; exact refl _, ?_⟩
    intro i l hi
    have ll' := Sle.mp l
    have hi' : i < start G (S n) := hw ▸ hi
    rw [look_tab (bitIn _) hi,send,(outIn G x).bit_tape]
    unfold out
    simp only [pin d (le_of_lt ll') hi',ite_eq_right (Ne.symm (ne_of_lt ll'))]
    rcases (fits d n (start G n)).1.2.1 i hi with h|h <;> rw [h] <;> simp

end IU633FO
