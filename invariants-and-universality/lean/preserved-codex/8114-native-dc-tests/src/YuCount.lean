import YuWeights

/-! Effective finite counts. Bounded quantification and cardinalities below
range over the model's omega, with the very same oracle throughout. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

variable {o a b : Fn M} {P Q : N M → Prop}
open Computes

def codeOf (M : Model.{u}) (p : Prop) : N M := if p then 0 else 1
def Check (o : Fn M) (P : N M → Prop) := Computes o (fun t => codeOf M (P t))

theorem zero_test {p : Prop} : codeOf M p = 0 ↔ p := by simp [codeOf,nz]
theorem Check.congr (d : Check o P) (e : ∀ i, P i ↔ Q i) : Check o Q :=
  (show P = Q from funext fun i => propext (e i)) ▸ d
theorem Check.localPred (h : Check o P) : LocalPred M P := by
  intro Γ A i t
  exact (((FnV.fixed h.1).call t).eq (Num.const 0)).congr (fun _ => zero_test)
theorem Check.choose (h : Check o P) (d : Computes o a) (e : Computes o b) :
    Computes o (fun t => if P t then a t else b t) :=
  (Computes.ifz h d e).cong fun _ => by simp only [zero_test]
theorem Check.neg (h : Check o P) : Check o (fun t => ¬ P t) :=
  (h.choose (kon 1) (kon 0)).cong fun t => by by_cases g : P t <;> simp [codeOf,g]
theorem Check.both (p : Check o P) (q : Check o Q) :
    Check o (fun t => P t ∧ Q t) :=
  (p.choose q (kon 1)).cong fun t => by by_cases h : P t <;> simp [codeOf,h]
theorem Check.lt (d : Computes o a) (e : Computes o b) :
    Check o (fun t => a t < b t) := d.iflt e (kon _) (kon _)
theorem Check.le (d : Computes o a) (e : Computes o b) :
    Check o (fun t => a t ≤ b t) :=
  ((Check.lt e d).neg).congr (Q:=fun t => a t ≤ b t) (fun _ =>
    ⟨fun u => (total _ _).resolve_right u,nlt⟩)
theorem Check.eq (d : Computes o a) (e : Computes o b) :
    Check o (fun t => a t = b t) :=
  ((Check.le d e).both (Check.le e d)).congr fun _ =>
    ⟨fun h => anti h.1 h.2,by intro h; rw [h]; exact ⟨refl _,refl _⟩⟩
theorem Check.pre (h : Check o P) (d : Computes o a) :
    Check o (fun t => P (a t)) := Computes.ap h d

def tally (P : N M → Prop) (m : N M) :=
  iter 0 (fun j z => if P j then S z else z) m

theorem tally_card (p : LocalPred M P) (m : N M) :
    Card (fun i => P i ∧ i < m) (tally P m) := by
  have s : Step (M:=M) (fun j z => if P j then S z else z) :=
    fun j z => Num.cond (p j) z.s z
  apply D.ind (r:=fun k => Card (fun i => P i ∧ i < k) (tally P k)) _ _ _ m
  · let n := Num.norm (V.root M)
    let i := Num.norm (V.last (base M))
    apply cardD (P:=fun t i => P i ∧ i < asN M t) ((p i).and (i.lt n.up))
    exact Num.iter (s:=fun _ j z => if P j then S z else z)
      (Num.const 0) n (s i.up (Num.norm (V.last _)))
  · rw [tally,iter_zero _ s]
    exact Card.zero fun _ h => lt0 _ h.2
  intro k ih
  rw [tally,iter_succ _ s]
  split
  · rename_i t
    refine ih.insert (x:=k) (fun r => ir _ r.2) (fun i => ?_)
    rw [ltS]
    exact ⟨fun ⟨a,b⟩ => b.elim Or.inr (fun u => Or.inl ⟨a,u⟩),
      by rintro (⟨a,b⟩|rfl); exact ⟨a,.inr b⟩; exact ⟨t,refl _⟩⟩
  rename_i t
  have e : (fun i => P i ∧ i < S k) = (fun i => P i ∧ i < k) := by
    funext i; apply propext
    exact ⟨fun ⟨a,b⟩ => ⟨a,(ltS.mp b).resolve_left (fun r => t (r ▸ a))⟩,
      fun ⟨a,b⟩ => ⟨a,trans b (next _)⟩⟩
  rw [e]
  exact ih

variable {T : N M → N M → Prop}

theorem tallyPC (d : Check o (fun i => T (lo i) (hi i))) (b : Computes o a) :
    Computes o (fun i => tally (T i) (a i)) := by
  have q : Check o (fun i => T (lo i) (lo (hi i))) :=
    (d.pre (ident.left.pair ident.right.left)).congr fun _ => by simp
  exact loop (s:=fun i j z => if T i j then S z else z) b (kon _)
    (q.choose ident.right.right.succ ident.right.right)

theorem testRow (d : Check o (fun i => T (lo i) (hi i))) (i : N M) :
    LocalPred M (T i) :=
  ((d.pre ((kon i).pair ident)).congr (Q:=T i) fun _ => by simp).localPred

theorem checkSome (d : Check o (fun i => T (lo i) (hi i))) (b : Computes o a) :
    Check o (fun i => ∃ j, j < a i ∧ T i j) := by
  apply ((Check.eq (tallyPC (T:=T) d b) (kon 0)).neg).congr
  intro i
  have c := tally_card (testRow (T:=T) d i) (a i)
  constructor
  · intro h
    apply Classical.byContradiction
    intro v
    exact h (c.eq (Card.zero (fun j t => v ⟨j,t.2,t.1⟩)))
  rintro ⟨j,l,t⟩ z
  rw [z] at c
  obtain ⟨_,_,r⟩ := c
  obtain ⟨k,h,_⟩ := (r j).mp ⟨t,l⟩
  exact lt0 k h

theorem checkEvery (d : Check o (fun i => T (lo i) (hi i))) (b : Computes o a) :
    Check o (fun i => ∀ j, j < a i → T i j) := by
  apply (checkSome (T:=fun i j => ¬ T i j) d.neg b).neg.congr
  intro i
  exact ⟨fun h j l => not_not.mp (fun t => h ⟨j,l,t⟩),fun h ⟨j,l,q⟩ => q (h j l)⟩

/-- A numerical bound on all canonical words, without a choice of enumeration. -/
def limitStep (i w : N M) := cp (S i) (cp 1 w)
def lastWord (n : N M) := iter (cp 0 0) limitStep n

theorem lastWordPC (h : Computes o a) : Computes o (fun i => lastWord (a i)) :=
  loop (s:=fun _ => limitStep) h (kon _)
    (ident.right.left.succ.pair ((kon 1).pair ident.right.right))

theorem cpMono {i j k l : N M} (h : i ≤ k) (t : j ≤ l) : cp i j ≤ cp k l :=
  sum_mono (monoT (sum_mono h t)) t

theorem level_le (n w : N M) (e : Level n w) : w ≤ lastWord n := by
  have s : Step (M:=M) limitStep := fun i z => i.s.cp ((Num.const _).cp z)
  apply D.ind (r:=fun k => ∀ u, Level k u → u ≤ lastWord k) _ _ _ n w e
  · let m := Num.norm (V.root M)
    let u := Num.norm (V.last (base M))
    apply D.allN
    exact (levelD m.up u).imp (u.le (Num.iter (s:=fun _ => limitStep)
      (Num.const _) m.up (s (Num.norm (V.last _)).up (Num.norm (V.last _)))))
  · intro u h
    rw [(level_zero _).mp h,lastWord,iter_zero _ s]
    exact refl _
  intro i ih v hv
  obtain ⟨t,g,r⟩ := parent hv
  have l : lo t = i := by obtain ⟨a,rfl⟩ := g; exact lo_tab _ _
  have k : hi t ≤ lastWord i := by
    obtain ⟨a,rfl⟩ := g
    rw [Cyl,IU823FO.tab,hi_cp]
    exact ll (cpR _ _) (ih _ ⟨a,rfl⟩)
  rw [lastWord,iter_succ _ s]
  rcases r with rfl|rfl
  · exact cpMono (by rw [l]; exact refl _) (cpMono (zle _) k)
  exact cpMono (by rw [l]; exact refl _) (cpMono (refl _) k)

theorem countLevelPC (d : Check o (fun i => T (lo i) (hi i))) (b : Computes o a)
    (sub : ∀ i w, T i w → Level (a i) w) :
    Computes o (fun i => count (T i)) := by
  apply (tallyPC (T:=T) d (lastWordPC b).succ).cong
  intro i
  have c := tally_card (testRow (T:=T) d i) (S (lastWord (a i)))
  have e : (fun w => T i w ∧ w < S (lastWord (a i))) = T i :=
    funext fun w => propext ⟨And.left,fun h => ⟨h,ltS.mpr (level_le _ _ (sub _ _ h))⟩⟩
  rw [e] at c
  exact c.value.symm

end IU8114
