import IU863TestsN
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Search
variable {o a b : Fn M} {P Q : N M → Prop}

def Found (w x : N M) := x < lo w ∧ look w x = 0
def Union (u : Fn M) (x : N M) := ∃ n, Found (u n) x
def Growing (u : Fn M) := ∀ n m, n ≤ m → ∀ x, Found (u n) x → Found (u m) x

/-- Numerical predicates with only positive finite use of a fact table. -/
structure Pos (o : Fn M) (R : (N M → Prop) → N M → Prop) : Prop where
  test : Test o (fun i => R (Found (lo i)) (hi i))
  mono : ∀ P Q : N M → Prop, (∀ z, P z → Q z) → ∀ x, R P x → R Q x
  approx : ∀ u : Fn M, Inside u → Growing u → ∀ x, R (Union u) x → ∃ n, R (Found (u n)) x

variable {R U : (N M → Prop) → N M → Prop}

theorem Pos.run (h : Pos o R) (u : Computes o a) (v : Computes o b) :
    Test o (fun i => R (Found (a i)) (b i)) := by
  simpa only [lo_cp,hi_cp] using h.test.pull (u.pair v)

theorem Pos.form (h : Pos o R) (u : Num A i) (v : Num A j) :
    D A (fun t => R (Found (i t)) (j t)) := by
  simpa only [lo_cp,hi_cp] using h.test.form (u.cp v)

theorem Pos.base (h : Test o P) : Pos o (fun _ => P) :=
  ⟨h.pull Computes.ident.right,fun _ _ _ _ => id,fun _ _ _ _ v => ⟨0,v⟩⟩
theorem Pos.fact (h : Computes o a) : Pos o (fun p i => p (a i)) := by
  have d := h.ap Computes.ident.right
  exact ⟨(Test.lt d Computes.ident.left.left).and
    (Test.eq (Computes.ident.left.look d) (.kon _)),fun _ _ g _ => g _,
    fun _ _ _ _ v => v⟩

theorem Pos.and (h : Pos o R) (v : Pos o U) :
    Pos o (fun p i => R p i ∧ U p i) := by
  refine ⟨h.test.and v.test,fun a b g x => And.imp (h.mono a b g x) (v.mono a b g x),?_⟩
  intro u d m i e
  obtain ⟨x,p⟩ := h.approx u d m i e.1
  obtain ⟨y,q⟩ := v.approx u d m i e.2
  exact ⟨cp x y,h.mono _ _ (m _ _ (cpL _ _)) i p,v.mono _ _ (m _ _ (cpR _ _)) i q⟩

theorem Pos.or (h : Pos o R) (v : Pos o U) :
    Pos o (fun p i => R p i ∨ U p i) := by
  refine ⟨h.test.or v.test,fun a b g x => Or.imp (h.mono a b g x) (v.mono a b g x),?_⟩
  rintro u d m i (e|e)
  · obtain ⟨x,p⟩ := h.approx u d m i e; exact ⟨x,.inl p⟩
  obtain ⟨x,p⟩ := v.approx u d m i e; exact ⟨x,.inr p⟩

theorem Pos.all {V : (N M → Prop) → N M → N M → Prop}
    (c : Computes o a) (h : Pos o (fun p i => V p (lo i) (hi i))) :
    Pos o (fun p x => ∀ j, j < a x → V p x j) := by
  have f (p q : N M → Prop) (g : ∀ z, p z → q z) (x j) : V p x j → V q x j := by
    simpa only [lo_cp,hi_cp] using h.mono p q g (cp x j)
  refine ⟨?_,fun p q g i t j l => f p q g i j (t j l),?_⟩
  · apply Test.all (c.ap Computes.ident.right)
    simpa only [lo_cp,hi_cp] using h.run Computes.ident.left.left
      (Computes.ident.left.right.pair Computes.ident.right)
  intro u d m x v
  have w (b : N M) : b ≤ a x → ∃ n, ∀ j, j < b → V (Found (u n)) x j := by
    apply D.ind (r:=fun b => b ≤ a x → ∃ n, ∀ j, j < b → V (Found (u n)) x j)
      _ (fun _ => ⟨0,fun i l => (lt0 _ l).elim⟩) _ b
    · apply D.imp; · fg
      apply D.exN; apply D.allN; apply D.imp; · fg
      simpa only [lo_cp,hi_cp] using h.form
        ((FnV.fixed d).call (Num.norm (IU823FO.V.last (IU823FO.base M))).up)
        ((Num.const x).cp (Num.norm (IU823FO.V.last _)))
    intro i ih l
    obtain ⟨y,j⟩ := ih (ll (.inr (next _)) l)
    have t : ∃ z, V (Found (u z)) x i := by
      have p := h.approx u d m (cp x i)
      simp only [lo_cp,hi_cp] at p
      exact p (v i (Sle.mp l))
    obtain ⟨z,t⟩ := t
    refine ⟨cp y z,fun j' g => ?_⟩
    rcases ltS.mp g with rfl|k
    · exact f _ _ (m _ _ (cpR _ _)) _ _ t
    exact f _ _ (m _ _ (cpL _ _)) _ _ (j _ k)
  exact w _ (refl _)

end Search

end IU863.Labels
end
