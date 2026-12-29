import RR.ModelCubeShell
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


theorem incoming (d l n y : N M) :
    LocalPred M (fun x => Face d l x y ∧ cap d l n x) :=
  fun t => (faceD d l t (Num.const _)).and (cap_pred d l n t)

theorem interior_cancel (v : n ≤ d) (u : panel d l n a y) (r : S s < l)
    (e : look y a = cp (S s) 0) : ¬boundary d l (cap d l n) y := by
  have p := cap_parent v u (tll (next s) (.inr r)) (.inr e)
  have q := cap_parent v u r (.inl e)
  apply alt_two (incoming _ _ _ _) (cell_bound p.1.1) (cell_bound q.1.1)
  · intro h
    have b := congrArg (fun z => look z a) h
    rw [at_same (tll u.2.1 v),at_same (tll u.2.1 v)] at b
    exact nlt (.inl (cp_inj b).1.symm) (next s)
  intro x _
  refine ⟨fun t => ?_,by rintro (rfl|rfl); exact p;exact q⟩
  obtain ⟨m,_,b,rfl⟩ := cap_choices v u (by rw [point,e,hi_cp]) t
  rcases b with b|b
  · rw [(cp_inj (e.symm.trans b)).1];exact .inr rfl
  rw [injS (cp_inj (e.symm.trans b)).1];exact .inl rfl

theorem boundary_panel (v : n ≤ d) (h : boundary d l (cap d l n) y) :
    ∃ a, panel d l n a y ∧ (look y a = cp 0 0 ∨ look y a = cp l 0) := by
  obtain ⟨x,_,⟨_,c,a,z⟩,g⟩ := alt_some (incoming _ _ _ _) h
  have u := cap_edge v g z c
  refine ⟨a,u,?_⟩
  rcases c.2 a z.1 with ⟨s,r,e⟩|⟨s,_,e⟩
  · rcases r with rfl|r
    · exact .inr e
    rcases casesN s with rfl|⟨t,rfl⟩
    · exact .inl e
    exact (interior_cancel v u r e h).elim
  exact (excl (by rw [edge,e,hi_cp]) (ends z.2.1).2).elim

theorem boundary_right (h : n < d) (b : 0 < l) (u : cap d l n y) :
    boundary d l (cap d l (S n)) y := by
  rcases casesN l with rfl|⟨s,rfl⟩
  · exact (ir _ b).elim
  have v := Sle.mpr h
  have c : panel d (S s) (S n) n y := by
    refine ⟨u.1,next _,fun i l e => u.2.1 _ ((ltS.mp l).resolve_left e),
      fun i w r => u.2.2 i w (ll (.inr (next _)) r)⟩
  have e := u.2.2 n h (refl _)
  have p := cap_parent v c (next s) (.inr e)
  apply alt_one (incoming _ _ _ _) (cell_bound p.1.1)
  intro x _
  refine ⟨fun t => ?_,by rintro rfl;exact p⟩
  obtain ⟨m,r,w,rfl⟩ := cap_choices v c (by rw [point,e,hi_cp]) t
  rcases w with w|w
  · exact (nlt (.inl (cp_inj (e.symm.trans w)).1) r).elim
  rw [injS (cp_inj (e.symm.trans w)).1]

end RR.Internal.Cubical
