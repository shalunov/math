import D8111Inclusion

/-! Transfer by the actual internal finite recursion tables. An
external induction over model naturals would be invalid here. -/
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

variable {I : Model.{u}}
namespace Inclusion
variable (E : Inclusion I M)

theorem iter_eq (b n : N I) {s : N I → N I → N I} {t : N M → N M → N M}
    (h : Step s) (e : ∀ i j, E.num (s i j) = t (E.num i) (E.num j)) :
    E.num (iter b s n) = iter (E.num b) t (E.num n) := by
  obtain ⟨G,d⟩ := trace_exists b h n
  have g : Trace (E.num b) t (E.num n) (E.map G) := by
    constructor
    · rw [← E.zero,← E.val_eq,d.1]
    intro k a
    obtain ⟨i,rfl⟩ := E.onto k
    rw [E.ltN] at a
    rw [← E.succ,← E.val_eq,← E.val_eq,d.2 i a,e]
  rw [d.unique,g.unique,E.val_eq]

theorem add (i j : N I) : E.num (plus i j) = plus (E.num i) (E.num j) :=
  E.iter_eq i j stS (fun _ a => E.succ a)
theorem tri_eq (i : N I) : E.num (tri i) = tri (E.num i) := by
  have h := E.iter_eq 0 i (s:=fun m n => plus n (S m)) (t:=fun m n => plus n (S m)) stT (fun m n => by rw [E.add,E.succ])
  rw [E.zero] at h; exact h
theorem pred_eq (i : N I) : E.num (pred i) = pred (E.num i) := by
  have h := E.iter_eq 0 i (s:=fun m _ => m) (t:=fun m _ => m) (fun n _ => n) (fun _ _ => rfl)
  rw [E.zero] at h; exact h
theorem cut_eq (i j : N I) : E.num (cut i j) = cut (E.num i) (E.num j) :=
  E.iter_eq i j (s:=fun _ n => pred n) (fun _ n => n.pred) (fun _ n => E.pred_eq n)
theorem cp_eq (i j : N I) : E.num (cp i j) = cp (E.num i) (E.num j) := by
  rw [cp,E.add,E.tri_eq,E.add]; rfl

theorem pickN (P : N I → Prop) (Q : N M → Prop) (e : ∀ i, Q (E.num i) ↔ P i) :
    E.num (pick 0 P) = pick 0 Q := by
  rw [← E.zero]
  exact transport_pick E.num _ P Q (fun i j => (E.eqN i j).mp) e (fun y _ => E.onto y)
theorem anyN (Q : N M → Prop) : (∃ i, Q i) ↔ ∃ i, Q (E.num i) :=
  ⟨fun ⟨i,h⟩ => by obtain ⟨j,rfl⟩ := E.onto i; exact ⟨j,h⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩
theorem allN (Q : N M → Prop) : (∀ i, Q i) ↔ ∀ i, Q (E.num i) :=
  ⟨fun h i => h _,fun h i => by obtain ⟨j,rfl⟩ := E.onto i; exact h j⟩

theorem lo_eq (i : N I) : E.num (lo i) = lo (E.num i) := by
  apply E.pickN
  intro a
  rw [E.anyN]
  exact exists_congr fun j => by rw [← E.cp_eq,E.eqN]
theorem hi_eq (i : N I) : E.num (hi i) = hi (E.num i) := by
  apply E.pickN
  intro a
  rw [E.anyN]
  exact exists_congr fun j => by rw [← E.cp_eq,E.eqN]
theorem pop_eq (i j : N I) : E.num (pop i j) = pop (E.num i) (E.num j) :=
  E.iter_eq i j (s:=fun _ n => hi n) (fun _ n => n.hi) (fun _ n => E.hi_eq n)
theorem look_eq (i j : N I) : E.num (look i j) = look (E.num i) (E.num j) := by
  rw [look,E.lo_eq,E.pop_eq,E.hi_eq,E.cut_eq,E.pred_eq,E.lo_eq]; rfl

theorem tab_eq {f : Fn I} {g : Fn M} (u : Inside f)
    (e : ∀ n, E.num (f n) = g (E.num n)) (n : N I) :
    E.num (tab n f) = tab (E.num n) g := by
  have d : Step (fun i w => cp (f i) w) := fun i w => ((FnV.fixed u).call i).cp w
  have h := E.iter_eq 0 n (s:=fun i w => cp (f i) w) (t:=fun i w => cp (g i) w) d (fun i w => by rw [E.cp_eq,e])
  rw [E.zero] at h
  change E.num (stack f n) = stack g (E.num n) at h
  rw [tab,E.cp_eq,h]; rfl

def real (r : Real I) : Real M :=
  ⟨E.map r.v,fun z h => by
    obtain ⟨x,t,rfl⟩ := (E.image _ _).mp h
    rw [← E.omega,E.mem]
    exact r.sub _ t⟩
theorem tag_eq (r : Real I) (i : N I) : E.num (tag r i) = tag (E.real r) (E.num i) := by
  apply E.pickN
  intro j
  change M.mem (cp (E.num i) (E.num j)).v (E.map r.v) ↔ _
  rw [← E.cp_eq]
  exact E.mem _ _
theorem child_eq (w i : N I) :
    E.num (child w i) = child (E.num w) (E.num i) := by
  rw [child,E.cp_eq,E.succ,E.lo_eq,E.cp_eq,E.hi_eq]; rfl

end Inclusion
end IU8111DC
