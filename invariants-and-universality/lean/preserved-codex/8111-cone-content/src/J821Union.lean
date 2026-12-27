import J821Budget
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {P Q T : N M → Prop} {m n k : N M}

theorem finite_level (h : LocalPred M P) (sub : ∀ w, P w → Level n w) : Card P (count P) :=
  counted h (by
    obtain ⟨b,e⟩ := (level_count n).bounded
    exact ⟨b,fun i t => e _ (sub _ t)⟩)

theorem minus_count (b : Card Q n) (p : LocalPred M P) (q : LocalPred M Q) :
    ∃ d, Card (fun w => Q w ∧ ¬P w) d ∧ d ≤ n := by
  obtain ⟨m,r⟩ := b.bounded
  have a := counted (P:=fun w => Q w ∧ ¬P w)
    (fun i => (q i).and (p i).neg) ⟨m,fun i h => r i h.1⟩
  exact ⟨_,a,a.subset b fun _ t => t.1⟩

theorem union_count (c : Card T k) (a : Card P m) (b : Card Q n)
    (p : LocalPred M P) (q : LocalPred M Q) (sub : ∀ w, T w → P w ∨ Q w) :
    k ≤ plus m n := by
  obtain ⟨l,r,e⟩ := minus_count b p q
  have u := a.add r (T:=fun i => P i ∨ Q i ∧ ¬P i)
    (fun _ x y => y.2 x) fun _ => Iff.rfl
  refine ll (c.subset u fun w h => ?_) (monoR _ e)
  exact (sub w h).elim Or.inl fun v =>
    if z : P w then .inl z else .inr ⟨v,z⟩

def SeqDef (M : Model.{u}) (F : N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}, Num A i → Num A j →
    D A (fun t => F (i t) (j t))

def Rows (F : N M → N M → Prop) (m w : N M) :=
  ∃ i, i < m ∧ F i w

variable {F : N M → N M → Prop}
theorem SeqDef.row (d : SeqDef M F) (i : N M) : LocalPred M (F i) :=
  fun j => d (Num.const _) j
theorem SeqDef.rows (d : SeqDef M F) : SeqDef M (Rows F) := by
  intro Γ A i j b c
  apply D.exN
  let t := Num.norm (V.last A)
  exact (t.lt b.up).and (d t c.up)
theorem SeqDef.size (d : SeqDef M F) (a : Num A i) :
    Num A (fun t => count (F (i t))) :=
  countD (P:=fun t => F (i t)) (d a.up (Num.norm (V.last _)))
theorem no_rows (F : N M → N M → Prop) : count (Rows F 0) = 0 :=
  (Card.zero (P:=Rows F 0) (fun _ ⟨_,l,_⟩ => lt0 _ l)).value
theorem rows_card (d : SeqDef M F) (sub : ∀ i w, F i w → Level n w) (m : N M) :
    Card (Rows F m) (count (Rows F m)) :=
  finite_level (SeqDef.row (F:=Rows F) d.rows m) (n:=n) (fun w ⟨i,_,h⟩ => sub i w h)

theorem rows_s (d : SeqDef M F) (sub : ∀ i w, F i w → Level n w) (m : N M) :
    count (Rows F (S m)) ≤ plus (count (Rows F m)) (count (F m)) := by
  apply union_count (rows_card d sub _) (rows_card d sub _)
    (finite_level (d.row m) (sub m)) (SeqDef.row (F:=Rows F) d.rows _) (d.row _)
  rintro w ⟨i,e,r⟩
  rcases ltS.mp e with rfl|a
  · exact .inr r
  · exact .inl ⟨i,a,r⟩

theorem uniform_sum (d : SeqDef M F) (sub : ∀ i w, F i w → Level n w)
    (cap : ∀ i, i < m → stretch (count (F i)) k ≤ pow n) :
    stretch (count (Rows F m)) k ≤ stretch m n := by
  apply D.ind (r:=fun j => j ≤ m → stretch (count (Rows F j)) k ≤ stretch j n) _ _ _ m (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((stretchD (SeqDef.size (F:=Rows F) d.rows i) (Num.const _)).le
      (stretchD i (Num.const _)))
  · intro _; rw [no_rows,zero_stretch,zero_stretch]; exact refl _
  · intro i ih l
    apply ll (stretch_mono k (rows_s d sub i))
    rw [stretch_add]
    have a : S i = plus i 1 := by rw [show (1:N M) = S 0 from rfl,ps,p0]
    rw [a,stretch_add]
    exact sum_mono (ih (ll (.inr (next _)) l)) (cap i (Sle.mp l))

theorem scaled_sum (d : SeqDef M F) (sub : ∀ i w, F i w → Level n w)
    (cap : ∀ i, i < pow m → stretch (count (F i)) (plus k m) ≤ pow n) :
    stretch (count (Rows F (pow m))) k ≤ pow n := by
  have q := uniform_sum d sub cap
  rw [stretch_assoc, show pow m = stretch 1 m from rfl,← stretch_assoc 1 m n,comm m n,stretch_assoc 1 n m] at q
  exact cancel_stretch q

theorem geom_sum (d : SeqDef M F) (sub : ∀ i w, F i w → Level n w)
    (cap : ∀ i, stretch (count (F i)) (plus k (S i)) ≤ pow n) (b : N M) :
    stretch (count (Rows F b)) k ≤ pow n := by
  have inv : plus (stretch (count (Rows F b)) (plus k b)) (pow n) ≤ stretch (pow n) b := by
    apply D.ind (r:=fun i =>
      plus (stretch (count (Rows F i)) (plus k i)) (pow n) ≤ stretch (pow n) i) _ _ _ b
    · let i := Num.norm (V.root M)
      exact ((stretchD (SeqDef.size (F:=Rows F) d.rows i) ((Num.const k).add i)).add
        (Num.const _)).le (stretchD (Num.const _) i)
    · rw [no_rows,zero_stretch,zp,stretch_zero]; exact refl _
    · intro i ih
      apply ll (monoL _ (stretch_mono _ (rows_s d sub i)))
      rw [stretch_add,stretch_s]
      apply ll (monoL _ (monoR _ (cap i)))
      rw [ps,stretch_s,add_assoc,← add_swap]
      exact sum_mono ih ih
  apply cancel_stretch (n:=b)
  rw [← stretch_assoc]
  exact ll (leP _ _) inv

end IU821FO

