import IU225Incidence
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

variable {g : Fn M} {s t : M.obj}

theorem coupled {P : Real M → Prop} (u : Perm A g) (p : Full P) :
    ∃ r t, P r ∧ P t ∧ ∀ i, A.Pos i → row t i = row r (g i) := by
  let R := fun a b => ∃ i k, A.Pos i ∧ a = cp i k ∧ b = cp (g i) k
  have fn : ∀ i j k, R i j → R i k → j = k := by
    rintro _ _ _ ⟨x,i,_,rfl,rfl⟩ ⟨y,j,_,e,rfl⟩
    obtain ⟨rfl,rfl⟩ := cp_inj e; rfl
  have inj : ∀ i j k, R i k → R j k → i = j := by
    rintro _ _ _ ⟨x,i,hx,rfl,rfl⟩ ⟨y,j,hy,rfl,e⟩
    obtain ⟨v,rfl⟩ := cp_inj e; rw [u.inj _ _ hx hy v]
  obtain ⟨f,h,w⟩ := extendWire R (spare A) (by
    obtain ⟨d,e⟩ := u.coded.repr
    unfold R; rw [e]; wfo) fn inj (by
      rintro _ _ _ ⟨x,i,hx,rfl,rfl⟩ e
      exact spare_out A ((cp_inj e).1 ▸ u.maps _ hx))
  have l : Full (fun r => ∃ t, P t ∧ ∀ i, A.Pos i → row t i = row r (g i)) := by
    refine transfer h ?_ p
    intro r t m ht
    refine ⟨t,ht,fun i hi => Real.by_mem (fun k => ?_)⟩
    rw [row_spec,row_spec]
    have e := m (cp i k)
    rw [w _ _ ⟨i,k,hi,rfl,rfl⟩] at e
    exact e.symm
  obtain ⟨r,v,t,e,k⟩ := inhabit (meet p l)
  exact ⟨r,t,v,e,k⟩

theorem roots_align (u : Perm A g) (e : ∀ x, A.Pos x → get a x = get b (g x))
    (d : M.obj) (hx : A.Pos x) :
    Has (roots A a d) x ↔ Has (roots A b d) (g x) := by
  rw [roots_spec,roots_spec,e x hx,and_iff_right hx,and_iff_right (u.maps _ hx)]

/-- Compare just this permutation, on just this target block.
The same output tuple can be used at the two inputs by orbit descent. -/
theorem Data.move (h : Data A B F H) (u : Perm A g) (v : Active M H q s) :
    ∃ t, Active M H q t ∧ ∀ x, A.Pos x → (Has s x ↔ Has t (g x)) := by
  obtain ⟨r,t,p,l,e⟩ := coupled u (h.heads.typical _ (h.heads.range _ _ v))
  obtain ⟨a,ha⟩ := draw_exists A t
  obtain ⟨b,hb⟩ := draw_exists A r
  have k (x) (hx : A.Pos x) : get a x = get b (g x) := by
    rw [ha.2 _ hx,hb.2 _ (u.maps _ hx),sample,sample,e _ hx,u.same _ hx]
  have aln : Align A a b := ⟨g,u,k⟩
  obtain ⟨d,vad⟩ := image_exists h.arrow ha
  have via : Image A B F b d := ⟨vad.1,by rw [← aln.eq]; exact vad.2⟩
  obtain ⟨y,hy,rfl⟩ := (l _ ha _ vad _).mp v
  exact ⟨_,(p _ hb _ via _).mpr ⟨y,hy,rfl⟩,fun _ hx => roots_align u k _ hx⟩

end IU225.Necessity
