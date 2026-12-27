import IU225Fresh
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

def InRow (B : ListCode M) (q y : N M) := B.Pos y ∧ lo y = q
def Image (A B : ListCode M) (F a b : M.obj) :=
  Rows B b ∧ read M F (orbitOf A a) = orbitOf B b
def Observe (A B : ListCode M) (F : M.obj) (P : M.obj → M.obj → Prop) :=
  fun r => ∀ a, Draw A r a → ∀ b, Image A B F a b → P a b

theorem image_exists (f : Arrow A B F) {r : Real M} (u : Draw A r a) :
    ∃ b, Image A B F a b := f.typed _ u.rows

theorem takeSample {P : M.obj → M.obj → Prop} (f : Arrow A B F)
    (u : Full (Observe A B F P)) : ∃ a b, Rows A a ∧ Image A B F a b ∧ P a b := by
  obtain ⟨r,h⟩ := inhabit u
  obtain ⟨a,v⟩ := draw_exists A r
  obtain ⟨b,k⟩ := image_exists f v
  exact ⟨a,b,v.rows,k,h _ v _ k⟩

theorem liftTest {P : M.obj → Prop} (p : Pushes A B F)
    (d : D (base M) P)
    (inv : ∀ b c, Align B b c → P b → P c)
    (h : Full (fun r => ∀ b, Draw B r b → P b)) :
    Full (Observe A B F (fun _ b => P b)) := by
  obtain ⟨T,t⟩ := sep (arraySpace M) d
  obtain ⟨E,e⟩ := sep (M.power (arraySpace M))
    (p:=fun o => ∀ b, M.mem b o → M.mem b T) (by fd)
  have u : Full (Event B E) := by
    apply h.mono
    intro r k b v
    refine (e _).mpr ⟨orbitMem _ _,fun c hc => ?_⟩
    obtain ⟨w,_,z⟩ := (orbit_spec _ _ _).mp hc
    exact (t _).mpr ⟨w,inv _ _ z (k b v)⟩
  apply ((p E).mpr u).mono
  intro r k a v b w
  have q := k _ v
  rw [w.2] at q
  obtain ⟨c,hc,z⟩ := normalize B b
  have l : Align B b c := ⟨_,perm_id B,fun i hi => (z i hi).symm⟩
  have mc := (orbit_spec B b c).mpr ⟨bounded hc (l.symm.rows w.1),hc,l⟩
  exact inv _ _ l.symm ((t c).mp (((e _).mp q).2 c mc)).2

theorem moveRow {g : Fn M} (hg : Perm B g) (hy : InRow B q y) :
    ∃ z, InRow B q z ∧ g z = y := by
  obtain ⟨z,hz,rfl⟩ := hg.onto _ hy.1
  exact ⟨z,⟨hz,(hg.same _ hz).symm.trans hy.2⟩,rfl⟩

theorem rowIndex (hy : InRow B q y) : hi y < B.len q ∧ cp q (hi y) = y := by
  rw [← hy.2]
  exact ⟨hy.1.2.2,hy.1.1⟩

theorem forbid (p : Pushes A B F) (q : N M) (c : Real M) :
    Full (Observe A B F (fun _ b => ∀ y, InRow B q y → get b y ≠ degree c)) := by
  apply liftTest (P:=fun b => ∀ y, InRow B q y → get b y ≠ degree c) p
  · unfold InRow; wfo
  · rintro b t ⟨g,h,e⟩ u y hy
    obtain ⟨x,hx,rfl⟩ := moveRow h hy
    rw [← e x hx.1]; exact u x hx
  have r : Full (fun t => ∀ i, i < B.len q → ¬ TLe (row t (cp q i)) c) := by
    apply finiteMeet (fun i t => ¬ TLe (row t (cp q i)) c)
    · unfold Full; fairD
    · exact fun _ _ => rowCone _ _
  apply r.mono
  intro t v b u y hy eq
  obtain ⟨lt,w⟩ := rowIndex hy
  have h := v _ lt
  rw [w] at h
  exact h ((join_r _ _).trans (sameDegree ((u.2 _ hy.1).symm.trans eq)))

end IU225.Necessity
