import J821Pigeon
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

variable {P Q : N M → Prop} {m n : N M} {f : Fn M}

theorem Lists.has (h : Lists P n f) {i} (l : i < n) : P (f i) :=
  (h.2 _).mpr ⟨i,l,rfl⟩

theorem Lists.card (h : Lists P n f) (a : Inside f) : Card P n := by
  obtain ⟨u,rfl⟩ := a.repr
  exact ⟨u,h⟩

def index (f : Fn M) (n x : N M) := pick 0 (fun i => i < n ∧ f i = x)
theorem index_in (h : Inside f) (n : N M) : Inside (index f n) := by
  obtain ⟨_,rfl⟩ := h.repr
  apply graph_exists; unfold index; apply Num.pick; fd

theorem Lists.recovers (h : Lists P n f) {x} (a : P x) :
    index f n x < n ∧ f (index f n x) = x := by
  obtain ⟨i,l,rfl⟩ := (h.2 _).mp a
  have r : index f n (f i) = i := pick_spec
    (p:=fun j => j < n ∧ f j = f i) ⟨l,rfl⟩ (fun j e => h.1 j i e.1 l e.2)
  rw [r]; exact ⟨l,rfl⟩

theorem compose {g : Fn M} (a : Inside f) (b : Inside g) :
    Inside (fun i => f (g i)) :=
  graph_exists ((FnV.fixed a).call ((FnV.fixed b).call (Num.norm (V.root M))))

theorem Card.le (a : Card P m) (b : Card Q n) (t : Inside f)
    (map : ∀ i, P i → Q (f i)) (inj : ∀ i j, P i → P j → f i = f j → i = j) :
    m ≤ n := by
  obtain ⟨u,e⟩ := a
  obtain ⟨v,r⟩ := b
  have ht := compose (index_in (fnVal M v) n) (compose t (fnVal M u))
  have d (i) (l : i < m) := r.recovers (map _ (e.has l))
  apply pigeon ht (fun i l => (d i l).1)
  intro i j l k w
  exact e.1 _ _ l k (inj _ _ (e.has l) (e.has k)
    ((d _ l).2.symm.trans ((congrArg (val M v) w).trans (d _ k).2)))

theorem Card.subset (a : Card P m) (b : Card Q n) (d : ∀ x, P x → Q x) : m ≤ n :=
  a.le b (f:=id) (graph_exists (Num.norm (V.root M))) d (fun _ _ _ _ e => e)

theorem Card.eq (a : Card P m) (b : Card P n) : m = n :=
  anti (a.subset b (fun _ => id)) (b.subset a (fun _ => id))

theorem Card.value (a : Card P m) : count P = m := pick_spec a (fun _ b => Card.eq b a)

theorem Card.zero (e : ∀ x, ¬P x) : Card P 0 :=
  ⟨M.empty,fun _ _ l => (lt0 _ l).elim,fun x =>
    ⟨fun h => (e x h).elim,fun ⟨_,l,_⟩ => (lt0 _ l).elim⟩⟩

theorem Card.insert (a : Card P n) {x : N M} (h : ¬P x)
    (e : ∀ y, Q y ↔ P y ∨ y = x) : Card Q (S n) := by
  obtain ⟨u,d⟩ := a
  let g := fun i => if i < n then val M u i else x
  have v : Inside g := graph_exists (by unfold g; fd)
  have b : g n = x := ite_eq_right (ir n)
  have c (i) (l : i < n) : g i = val M u i := ite_eq_left l
  apply Lists.card _ v
  constructor
  · intro i j l k t
    rcases ltS.mp l with rfl|l <;> rcases ltS.mp k with rfl|k
    · rfl
    · rw [b,c _ k] at t; exact (h (t.symm ▸ d.has k)).elim
    · rw [b,c _ l] at t; exact (h (t ▸ d.has l)).elim
    · rw [c _ l,c _ k] at t; exact d.1 _ _ l k t
  · intro y; rw [e,d.2]
    constructor
    · rintro (⟨i,l,rfl⟩|rfl)
      · exact ⟨i,trans l (next _),c i l⟩
      · exact ⟨n,next _,b⟩
    · rintro ⟨i,l,rfl⟩
      rcases ltS.mp l with rfl|l
      · exact .inr b
      · exact .inl ⟨i,l,(c _ l).symm⟩

theorem initial_count (d : LocalPred M P) (m : N M) :
    ∃ n, Card (fun i => P i ∧ i < m) n := by
  apply D.ind (r:=fun t => ∃ n, Card (fun i => P i ∧ i < t) n) _ _ _ m
  · apply D.exN
    let b := Num.norm (V.root M)
    let c := Num.norm (V.last (base M))
    let i := Num.norm (V.last (base M).up)
    exact cardD (P:=fun p l => P l ∧ l < asN M p.1) ((d i).and (i.lt b.up.up)) c
  · exact ⟨0,Card.zero (fun _ a => lt0 _ a.2)⟩
  · rintro i ⟨n,h⟩
    by_cases p : P i
    · refine ⟨S n,h.insert (x:=i) (fun r => ir _ r.2) (fun x => ?_)⟩
      rw [ltS]
      exact ⟨fun ⟨a,b⟩ => b.elim Or.inr (fun t => Or.inl ⟨a,t⟩),
        by rintro (⟨a,b⟩|rfl); exact ⟨a,.inr b⟩; exact ⟨p,refl _⟩⟩
    · have e : (fun x => P x ∧ x < S i) = (fun x => P x ∧ x < i) := by
        funext x; apply propext
        exact ⟨fun ⟨a,b⟩ => ⟨a,(ltS.mp b).resolve_left (fun r => p (r ▸ a))⟩,
          fun ⟨a,b⟩ => ⟨a,trans b (next _)⟩⟩
      rw [e]; exact ⟨n,h⟩

theorem counted (d : LocalPred M P) (b : Bounded P) : Card P (count P) := by
  obtain ⟨m,r⟩ := b
  obtain ⟨n,h⟩ := initial_count d m
  have e : (fun i => P i ∧ i < m) = P :=
    funext fun i => propext ⟨And.left,fun p => ⟨p,r _ p⟩⟩
  rw [e] at h
  rwa [h.value]

end IU821FO

