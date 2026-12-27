import S223Miss
open IU16410 IU823FO IU821FO IU222FO IU221FO Classical
noncomputable section
namespace IU223FO.Lists
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z e B : M.obj} {n m w b : N M}
variable {W₀ C x y : Real M}

/-- Tests compare the distinguished missed entry at the first draw
to *some* slot at the other draw. The two lists can overlap without
being equal. -/
theorem tail_test (l : RealList M I B) (h : Marked M I e B W₀ C)
    (a : ¬ OpenAt W₀ 0 x) (d : ¬ OpenAt W₀ 0 y) (t : RowTail y x) :
    ∃ n, ∀ m, test W₀ C n m x y := by
  obtain ⟨r,⟨f,_⟩,r'⟩ := h x a
  obtain ⟨s,⟨g,_⟩,s'⟩ := h y d
  obtain ⟨z,u,v⟩ := f.1 0
  have eq := l.2 _ _ (sample_rows _ _ _) (sample_rows _ _ _) (Dyadic.sample_flip I e t)
  obtain ⟨j,b⟩ := g.2 z (eq.symm ▸ v)
  refine ⟨j,fun m => ⟨fun p => a (stage_open _ p),fun p => d (stage_open _ p),?_⟩⟩
  intro k i w p q
  exact ((digit r' u k i).mp (stage_open _ p)).symm.trans
    ((digit s' b k w).mp (stage_open _ q))

theorem hit_missed (h : Marked M I e B W₀ C) (t : ∀ m, test W₀ C n m x y) :
    ∃ z, Miss M I B (sample I e x) z ∧ M.mem z (read M B (sample I e y)) := by
  have p : ¬ OpenAt W₀ 0 x := fun u =>
    ((covered _ _ _).mp u).elim fun j v => (t j).1 v
  have q : ¬ OpenAt W₀ 0 y := fun u =>
    ((covered _ _ _).mp u).elim fun j v => (t j).2.1 v
  obtain ⟨r,⟨f,a⟩,r'⟩ := h x p
  obtain ⟨s,⟨g,_⟩,s'⟩ := h y q
  obtain ⟨u,i,_⟩ := f.1 0
  obtain ⟨v,j,b⟩ := g.1 n
  have eq : u = v := by
    apply Real.by_bit
    intro l
    obtain ⟨k,w⟩ := (covered _ _ _).mp ((digit r' i l _).mpr rfl)
    obtain ⟨m,d⟩ := (covered _ _ _).mp ((digit s' j l _).mpr rfl)
    exact (t (plus k m)).2.2 l _ _ (stage_mono (leP _ _) _ w) (stage_mono (leQ _ _) _ d)
  exact ⟨u.v,a _ i,eq.symm ▸ b⟩

/-- A row-tail test cannot be cheap on every extension. Here the
dyadic exponent is fixed as a function of the competing slot. -/
theorem missed_lower (ad : AD M) (l : RealList M I B) (h : Marked M I e B W₀ C)
    (large : Large W₀ b) : ∃ n p, IU221FO.Lower W₀ C n p (plus (S b) (S n)) := by
  obtain ⟨m,E,k,v⟩ := truncate_open W₀ (S b)
  have go_or : (∀ i p, ∃ q, Low W₀ C (S b) i p q) ∨
      (∃ n p, IU221FO.Lower W₀ C n p (plus (S b) (S n))) := by
    apply or_iff_not_imp_right.mpr
    intro no i p
    apply byContradiction
    intro bad
    exact no ⟨i,p,fun q f => (total _ _).resolve_left (fun r => bad ⟨q,f,r⟩)⟩
  refine go_or.resolve_left ?_
  intro go
  let O : Real M := ⟨M.empty,fun z u => (M.empty_spec _ u).elim⟩
  obtain ⟨c,hc,e0,d⟩ := branch (P:=fun _ : N M => (0 : N M) = 0) (fun _ => by fo)
    (lowD W₀ C (S b)) (b:=Cyl O m) rfl (fun i p _ => go i p) (fun _ _ _ _ => rfl)
  obtain ⟨z,s⟩ := fusion hc (fun i => (d i).1.1)
  have agree (r : Real M) : Agree (addBits r z) r m := by
    intro i hi
    apply zero_bit
    rw [← agreeCyl (show InCyl z (Cyl O m) from e0 ▸ s 0) i hi]
    exact ite_eq_right (M.empty_spec _)
  have err := translate_thin (P:=OpenAt E (S b)) (n:=S b) ⟨E,k,fun _ => id⟩ z
  apply (large_iff _ _).mp large
  apply ((cheap_chain ad hc d s).either err).sub
  intro r a
  by_cases y : OpenAt W₀ 0 (addBits r z)
  · refine .inr ((v _ y).resolve_left ?_)
    exact fun g => a (stage_open _ (stageL _ _ _ _ _ (agree r) g))
  exact .inl (tail_test l h a y (frozen_tail hc (fun i => (d i).1) s r))

end IU223FO.Lists
