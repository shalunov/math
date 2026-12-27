import IU873Adequacy
/-! Construction and validation of internally finite execution records.
No bound on the input range or the number of registers is external. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


theorem validD (ho : Inside o) (p : Num A i) (r : Num A j) (n : Num A k) :
    D A (fun z => Valid o (i z) (j z) (k z)) := by
  obtain ⟨q,h,e⟩ := check_valid ho Computes.ident.left Computes.ident.right.left
    Computes.ident.right.right
  exact (((FnV.fixed h.1).call (p.cp (r.cp n))).eq (Num.const 0)).congr fun z => by
    simpa only [lo_cp,hi_cp] using e (cp (i z) (cp (j z) (k z)))

variable {F : M.obj} {p n : N M}

def Executes (o : Fn M) (p : N M) (F : M.obj) (n : N M) :=
  ∀ i, i < n → IU823FO.Machine.Row o F i (look p i) (cell M F i)

theorem sound {r : N M} (c : Executes o p F n) (h : Valid o p r n) :
    ∀ j, j < n → ∀ t, avail r j t → tag r j t = cell M F j t := by
  let R := fun j t => avail r j t → tag r j t = cell M F j t
  have d (k : N M) : ∀ j, j < k → j < n → ∀ t, R j t := by
    apply D.ind (r:=fun k => ∀ j, j < k → j < n → ∀ t, R j t) _ _ _ k
    · unfold R avail tag cell IU823FO.Machine.entry;fw
    · exact fun j e => (lt0 j e).elim
    intro i ih j l b t
    rcases ltS.mp l with e|v
    · subst i
      suffices ∀ m, ∀ x, x < m → R j x from this _ _ (next t)
      intro m
      apply D.ind (r:=fun m => ∀ x, x < m → R j x) _ _ _ m
      · unfold R avail tag cell IU823FO.Machine.entry;fw
      · exact fun x e => (lt0 x e).elim
      intro u prev x l
      rcases ltS.mp l with e|v
      · subst u
        exact fun s => line_sound (c _ b)
          (fun k z => ih _ z (trans z b)) (fun i t => prev i t (trans t s)) (h _ b _ s)
      exact prev x v
    exact ih j v b t
  exact fun j e => d n j e e

def Ready (o : Fn M) (p : N M) (F : M.obj) (i d r : N M) :=
  (∀ j, j < i → d ≤ lo (look r j) ∧
    ∀ x, avail r j x → tag r j x = cell M F j x) ∧
  ∀ s, (∀ j, j < i → look s j = look r j) → Valid o p s i

theorem readyD (ho : Inside o) (P : N M) (U : M.obj) (u : Num A i)
    (v : Num A j) (b : Num A k) :
    D A (fun t => Ready o P U (i t) (j t) (k t)) := by
  unfold Ready avail tag cell IU823FO.Machine.entry
  repeat' first | with_reducible apply validD ho | fo6

theorem complete (ho : Inside o) (c : Executes o p F n) (d : N M) :
    ∃ r, Ready o p F n d r := by
  suffices ∀ i, i ≤ n → ∀ b, ∃ r, Ready o p F i b r from this _ (refl _) d
  intro i
  apply D.ind (r:=fun i => i ≤ n → ∀ b, ∃ r, Ready o p F i b r) _ _ _ i
  · repeat' first | with_reducible apply readyD ho | fo6
  · exact fun _ _ => ⟨0,fun j h => (lt0 _ h).elim,fun _ _ j h => (lt0 _ h).elim⟩
  intro k ih l b
  obtain ⟨m,t⟩ := finite_bound (demand_in F k (look p k)) b
  obtain ⟨r,a,g⟩ := ih (ll (.inr (next _)) l) (plus b m)
  let w := tab b (cell M F k)
  let f := fun j => if j < k then look r j else w
  have fn : Inside f := graph_exists (by unfold f; fw)
  let u := tab (S k) f
  have old (j) (h : j < k) : look u j = look r j :=
    (look_tab fn (trans h (next _))).trans (ite_eq_left h)
  have last : look u k = w := (look_tab fn (next k)).trans (ite_eq_right (ir k))
  have width : lo (look u k) = b := by rw [last,lo_tab]
  have valk (x) (h : x < b) : tag u k x = cell M F k x := by
    rw [tag,last]
    exact look_tab (show Inside (cell M F k) from fnVal _ _) h
  refine ⟨u,fun j hj => ?_,fun s eq j hj x hx => ?_⟩
  · rcases ltS.mp hj with e|v
    · subst j
      exact ⟨.inl width.symm,fun x h => valk x (tll h (.inl width))⟩
    unfold avail tag
    rw [old j v]
    exact ⟨ll (leP _ _) (a j v).1,(a j v).2⟩
  · have prev (j) (v : j < k) : look s j = look r j :=
      (eq _ (trans v (next _))).trans (old j v)
    rcases ltS.mp hj with e|v
    · subst j
      have ew : lo (look s k) = b := by rw [eq k (next _),width]
      rw [ew] at hx
      have vk (y) (t : y < b) : tag s k y = cell M F k y := by
        rw [tag,eq _ (next _)];exact valk y t
      rw [vk _ hx]
      refine line_complete (c k (Sle.mp l)) ?_ (fun y q => vk y (trans q hx))
      intro j v y e
      have z := tll e (ll (t x hx) (ll (leQ _ _) (a j v).1))
      unfold avail tag
      rw [prev _ v];exact ⟨z,(a j v).2 y z⟩
    exact g s prev _ v _ hx

end IU873.Machine
