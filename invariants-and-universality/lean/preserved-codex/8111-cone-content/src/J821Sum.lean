import J821Counts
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

variable {P Q T : N M → Prop} {m n : N M} {f : Fn M}

theorem Card.bounded (a : Card P n) : Bounded P := by
  obtain ⟨u,e⟩ := a
  obtain ⟨k,d⟩ := finite_bound (fnVal M u) n
  refine ⟨S k,fun x h => ?_⟩
  obtain ⟨i,l,rfl⟩ := (e.2 x).mp h
  exact ltS.mpr (d _ l)

theorem Card.one {a : N M} (e : ∀ x, P x ↔ x = a) : Card P 1 := by
  apply Card.insert (P:=fun _ => False) (x:=a) (Card.zero fun _ => id) (fun p => p)
  intro x; simp [e]

theorem Card.map (h : Card P n) (r : Inside f)
    (inj : ∀ i j, P i → P j → f i = f j → i = j)
    (e : ∀ x, Q x ↔ ∃ i, P i ∧ f i = x) : Card Q n := by
  obtain ⟨u,d⟩ := h
  apply Lists.card _ (compose r (fnVal M u))
  constructor
  · exact fun i j l k t => d.1 _ _ l k (inj _ _ (d.has l) (d.has k) t)
  · intro x; rw [e]
    constructor
    · rintro ⟨a,k,rfl⟩
      obtain ⟨i,l,rfl⟩ := (d.2 _).mp k
      exact ⟨i,l,rfl⟩
    · rintro ⟨i,l,rfl⟩
      exact ⟨_,d.has l,rfl⟩

theorem Card.add (h : Card P m) (k : Card Q n) (dis : ∀ x, P x → Q x → False)
    (e : ∀ x, T x ↔ P x ∨ Q x) : Card T (plus m n) := by
  obtain ⟨u,b⟩ := h
  obtain ⟨v,c⟩ := k
  let g := fun i => if i < m then val M u i else val M v (offset m i)
  have d : Inside g := by
    apply graph_exists; unfold g offset; apply Num.cond
    · fd
    · fd
    · apply Num.val (V.const _); apply Num.pick; fd
  have l (i) (a : i < m) : g i = val M u i := ite_eq_left a
  have r (i) : g (plus m i) = val M v i := by
    unfold g; rw [ite_eq_right (nlt (leP _ _)),offset_eq]
  apply Lists.card _ d
  constructor
  · intro i j ha ht q
    rcases split_sum m n i ha with a|⟨i,a,rfl⟩ <;>
      rcases split_sum m n j ht with t|⟨j,t,rfl⟩
    · rw [l i a,l j t] at q; exact b.1 i j a t q
    · rw [l i a,r] at q; exact (dis _ (b.has a) (q.symm ▸ c.has t)).elim
    · rw [r,l j t] at q; exact (dis _ (b.has t) (q ▸ c.has a)).elim
    · rw [r,r] at q; exact congrArg (plus m) (c.1 i j a t q)
  · intro x; rw [e,b.2,c.2]
    constructor
    · rintro (⟨i,a,rfl⟩|⟨i,a,rfl⟩)
      · exact ⟨i,tll a (leP _ _),l i a⟩
      · exact ⟨plus m i,strictR _ a,r i⟩
    · rintro ⟨i,a,rfl⟩
      rcases split_sum m n i a with t|⟨j,t,rfl⟩
      · exact .inl ⟨i,t,(l i t).symm⟩
      · exact .inr ⟨j,t,(r j).symm⟩

def Copies (P : N M → Prop) (k : N M) (u : N M) :=
  ∃ w v, u = cp w v ∧ P w ∧ Level k v
def extend (w b : N M) := cp (S (lo w)) (cp b (hi w))
def stretch (n k : N M) := iter n (fun _ i => ev i) k
def pow (k : N M) := stretch 1 k

theorem stretchD (d : Num A i) (b : Num A j) :
    Num A (fun a => stretch (i a) (j a)) :=
  Num.iter (s:=fun _ _ t => plus t t) d b
    ((Num.norm (V.last _)).add (Num.norm (V.last _)))

theorem dblStep : Step (M:=M) (fun _ i => ev i) := fun _ h => h.add h
@[simp] theorem stretch_zero (n : N M) : stretch n 0 = n := iter_zero _ dblStep
@[simp] theorem stretch_s (n k : N M) : stretch n (S k) = plus (stretch n k) (stretch n k) :=
  iter_succ _ dblStep _

theorem cyl_extend (a : Real M) (n : N M) :
    Cyl a (S n) = extend (Cyl a n) (bit a n) := by
  simp only [Cyl,tab,stack_s (bitIn a),extend,lo_cp,hi_cp]

theorem cyl_eq {a b : Real M} (h : Agree a b n) : Cyl a n = Cyl b n := by
  apply D.ind (r:=fun i => Agree a b i → Cyl a i = Cyl b i) _ _ _ n h
  · jl
  · intro _
    have e (z : Real M) : stack (bit z) 0 = 0 :=
      iter_zero _ (s:=fun i w => cp (bit z i) w)
        (fun i w => ((FnV.fixed (bitIn z)).call i).cp w)
    simp only [Cyl,tab,e]
  · intro i r e
    rw [cyl_extend,cyl_extend,r (e.mono (.inr (next i))),e i (next i)]

theorem level_zero (u : N M) : Level 0 u ↔ u = cp 0 0 := by
  have e (a : Real M) : Cyl a 0 = cp 0 0 := by
    have l : stack (bit a) 0 = 0 :=
      iter_zero _ (s:=fun i w => cp (bit a i) w)
        (fun i w => ((FnV.fixed (bitIn a)).call i).cp w)
    rw [Cyl,tab,l]
  exact ⟨fun ⟨a,r⟩ => r.trans (e a),fun h => ⟨view M M.empty,h.trans (e _).symm⟩⟩

end IU821FO

