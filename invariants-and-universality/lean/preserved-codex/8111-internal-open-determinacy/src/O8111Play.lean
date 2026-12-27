import O8111Strategies

/-! Verification on the original strategy addresses. A hypothetical hit-free opener play yields a decreasing sequence in the model. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

namespace Reach

theorem fixed_left (p : Plays M) (m : Num A i) :
    Num A (fun t => left p (i t)) :=
  (Num.const 0).cp (m.cp (Num.history (FnV.fixed p.1.2) (FnV.fixed p.2.2) m))

theorem no_descent {f : N M → M.obj} (v : V (base M) (fun z => f (asN M z))) :
    ¬∀ n, M.mem (f (S n)) (f n) := by
  intro d
  obtain ⟨R,r⟩ := replace M.omega v
  have a (n : N M) : M.mem (f n) R :=
    (r _).mpr ⟨_,n.ok,by rw [asN_v]⟩
  obtain ⟨z,t,e⟩ := M.foundation R (fun h => M.empty_spec _ (h ▸ a 0))
  obtain ⟨i,_,rfl⟩ := (r _).mp t
  exact e _ (d (asN M i)) (a _)

theorem first_drop (a : Data O X G) (f : follows True (opener O X G) p)
    (w : Won O (left p n)) (m : ¬Hit O (left p n)) :
    Lower O (left p n) (right p n) := by
  have e : p.1.val n = opener O X G (key p n) := by
    simpa only [ite_true,key] using f n
  have s := (opener_least a (key p n) w m).1
  have b := s.2.2.2.1
  have c := s.2.2.2.2
  rw [a.value,a.value] at c
  rw [← play_first p n]
  rw [e]
  exact ⟨(a.region _).mp b,c⟩

theorem second_drop (w : Won O (right p n)) :
    Lower O (right p n) (left p (S n)) := by
  rcases force_lower w (no_right _ _ _) with ⟨e,_⟩|⟨_,d⟩
  · simp only [right,lo_cp] at e
    exact (nz e).elim
  rw [← play_second p n]
  exact d _

theorem fall (a : Data O X G) (f : follows True (opener O X G) p)
    (w : Won O (left p n)) (m : ¬Hit O (left p n)) :
    Lower O (left p n) (left p (S n)) := by
  obtain ⟨u,d⟩ := first_drop a f w m
  obtain ⟨v,e⟩ := second_drop u
  exact ⟨v,(rank_ordinal O (left p n)).1 _ d _ e⟩

theorem eventually_hit (a : Data O X G) (b : Won O (root M))
    (f : follows True (opener O X G) p) : ∃ n, Hit O (left p n) := by
  apply not_not.mp
  intro never
  have w (n : N M) : Won O (left p n) := by
    apply D.ind (r:=fun i => Won O (left p i))
      (wonD O (fixed_left p (Num.norm (V.root M)))) _ _ n
    · rw [initial]; exact b
    exact fun i d => (fall a f d (fun e => never ⟨i,e⟩)).1
  exact no_descent (f:=fun i => rank O (left p i))
    (rankD O (fixed_left p (Num.norm (V.root M))))
    (fun i => (fall a f (w i) (fun e => never ⟨i,e⟩)).2)

theorem never_hit (a : Data O X G) (b : ¬Won O (root M))
    (f : follows False (blocker X) p) (n : N M) : ¬Hit O (left p n) := by
  suffices h : ¬Won O (left p n) from fun e => h (goal e)
  apply D.ind (r:=fun i => ¬ Won O (left p i))
    (wonD O (fixed_left p (Num.norm (V.root M)))).neg _ _ n
  · rw [initial]; exact b
  intro i h
  have u : ¬ Won O (right p i) := by
    rw [← play_first p i]
    exact stay_out (x:=key p i) ⟨p,i,.inl rfl⟩ h _
  let z := cp (key p i) (p.1.val i)
  have d := (blocker_least a z ⟨p,i,.inr rfl⟩ u).1.2.2
  have e : p.2.val i = blocker X z := by simpa only [ite_false,z,key] using f i
  rw [← play_second p i,e]
  exact fun r => d ((a.region _).mpr r)

end Reach

end IU8111DC
