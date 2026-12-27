import IU882RayPayload
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}


theorem cofinal {A : M.obj} (h : Can M A) (r : Real M) :
    ∃ t : Real M, TLe r t ∧ M.mem (cls t) A := by
  obtain ⟨f,g,k⟩ := h
  obtain ⟨q,b,d⟩ := respond _ (sendIn r) g
  exact ⟨_,payload r b,k _ _ (sendIn r) b d⟩

theorem identical {L W} (h : Ultra M (Deg M) L) (l : Martin M L)
    (w : Ultra M (Deg M) W)
    (dense : ∀ A, M.mem A W → ∀ r : Real M, ∃ t : Real M, TLe r t ∧ M.mem (degree t) A) :
    ∀ A, M.sub A (Deg M) → (M.mem A L ↔ M.mem A W) := by
  have incl (A) (a : M.mem A L) : M.mem A W := by
    obtain ⟨r,d⟩ := (l A (h.sub a)).mp a
    rcases w.2.2.2.2 A (h.sub a) with b|⟨B,b,u⟩
    · exact b
    obtain ⟨t,e,f⟩ := dense B b r
    exact (u _ f (d _ e)).elim
  intro A s
  refine ⟨incl _,fun a => ?_⟩
  rcases h.2.2.2.2 A s with b|⟨B,b,u⟩
  · exact b
  obtain ⟨r,d⟩ := (l B (h.sub b)).mp b
  obtain ⟨t,e,f⟩ := dense A a r
  exact (u _ (d _ e) f).elim

/-- The degree map is induced by the identity on Cantor space.
This gives a continuous lift, in particular a Borel lift. -/
theorem lifted_projection (M : Model.{u}) :
    ∃ (f g : M.obj) (c : Real M), Maps M (Q M) (Deg M) f ∧
      (∀ x : Real M, read M f (cls x) = degree x) ∧ Coded M g c ∧
      (∀ x : Real M, read M g x.v = x.v) ∧
      ∀ x : Real M, read M f (cls x) = degree (view M (read M g x.v)) := by
  obtain ⟨f,m,t⟩ := descend (Deg M) degree (fun a => V.degree a)
    (fun _ => (deg_spec _).mpr ⟨_,rfl⟩)
    (fun _ _ e => (degree_eq _ _).mpr ⟨e.le,e.symm.le⟩)
  obtain ⟨g,k,p⟩ := realize (C M) (C M) id (V.root M) (fun _ => id)
  have d (x : Real M) : read M g x.v = x.v := p _ ((C_spec _).mpr ⟨_,rfl⟩)
  have lc : Local M g := by
    intro x i
    let w := tab (S i) (bit x)
    have a : Cylinder w x := by
      intro j hj
      rw [show lo w = S i from lo_tab _ _] at hj
      rw [show look w j = bit x j from look_tab (bitIn x) hj,bit_bool]
    refine ⟨w,a,fun y b => ?_⟩
    have l : i < lo w := by rw [show lo w = S i from lo_tab _ _]; exact next _
    have e := (a i l).trans (b i l).symm
    rw [d,d]
    unfold bit at e
    by_cases u : M.mem i.v x.v <;> by_cases v : M.mem i.v y.v <;>
      simp [u,v,nz,Ne.symm nz] at e ⊢
  obtain ⟨c,r⟩ := real_code k lc
  exact ⟨f,g,c,m,t,r,d,fun x => by rw [t,d,view_eq]⟩

/-- CJMST Theorem 1.8 in the original model, by the direct three-play game. -/
theorem above_martin (ad : AD M) :
    ∃ (V f g : M.obj) (c : Real M), Ultra M (Q M) V ∧
      (∀ A, M.sub A (Q M) → (M.mem A V ↔ Can M A)) ∧
      Maps M (Q M) (Deg M) f ∧ Coded M g c ∧
      (∀ x : Real M, read M g x.v = x.v) ∧
      (∀ x : Real M, read M f (cls x) = degree (view M (read M g x.v))) ∧
      ∀ L, Ultra M (Deg M) L → Martin M L →
        ∀ A, M.sub A (Deg M) → (M.mem A L ↔ M.mem (inv M (Q M) f A) V) := by
  obtain ⟨V,v,k⟩ := law ad
  obtain ⟨f,g,c,m,d,h,j,u⟩ := lifted_projection M
  obtain ⟨W,w,e⟩ := push_along v m
  refine ⟨V,f,g,c,v,k,m,h,j,u,fun L l a A s => ?_⟩
  apply Iff.trans _ (e A s)
  apply identical l a w _ A s
  intro B b r
  obtain ⟨t,y,z⟩ := cofinal ((k _ (inv_sub _ _ _)).mp ((e B (w.sub b)).mp b)) r
  have q := ((inv_spec _ _ _ _).mp z).2
  rw [d] at q
  exact ⟨t,y,q⟩

theorem cjmst (ad : AD M) : CJMST M := by
  obtain ⟨V,f,_,_,v,_,m,_,_,_,p⟩ := above_martin ad
  exact fun L l a => ⟨V,v,f,m,p L l a⟩
end IU882.Ray
