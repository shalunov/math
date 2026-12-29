import RR.ModelGridInflate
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


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

abbrev Plane (d n : N M) (f : Fn M) :=
  Lists (Copies (Level d) n) (pow (plus d n)) f

def plane (f g : Fn M) (i : N M) := cp (f (lo (g i))) (hi (g i))

theorem plane_in (u : Inside f) (v : Inside g) : Inside (plane f g) := by
  let x := (FnV.fixed v).call (Num.norm (V.root M))
  exact graph_exists (((FnV.fixed u).call x.lo).cp x.hi)

theorem plane_lists (u : Lists (Level d) (pow d) f)
    (v : Lists (Outside d n) (pow (plus d n)) g) : Plane d n (plane f g) := by
  constructor
  · intro i j a b e
    obtain ⟨r,z,t,o,_⟩ := v.has a
    obtain ⟨s,w,c,l,_⟩ := v.has b
    simp only [plane,t,c,lo_cp,hi_cp] at e
    obtain ⟨p,rfl⟩ := cp_inj e
    exact v.1 _ _ a b (by rw [t,c,u.1 _ _ o l p])
  intro x
  constructor
  · rintro ⟨r,z,rfl,a,b⟩
    obtain ⟨i,h,rfl⟩ := (u.2 _).mp a
    obtain ⟨j,l,e⟩ := (v.2 (cp i z)).mp ⟨_,_,rfl,h,b⟩
    refine ⟨j,l,?_⟩
    simp only [plane,e,lo_cp,hi_cp]
  rintro ⟨i,h,rfl⟩
  obtain ⟨r,z,t,o,c⟩ := v.has h
  exact ⟨f r,z,by simp only [plane,t,lo_cp,hi_cp],u.has o,c⟩

theorem same_card (p : Card P n) (q : Card Q n) (e : ∀ i, P i → Q i) :
    ∀ i, Q i → P i := by
  intro i h
  apply Classical.byContradiction
  intro b
  have t : Card (fun z => P z ∨ z = i) (S n) := p.insert b (fun _ => Iff.rfl)
  exact ir n (Sle.mp (t.subset q (fun z a => a.elim (e _) (fun g => g.symm ▸ h))))

theorem plane_of_inj (a : Inside f)
    (b : ∀ i, i < pow (plus d n) → Copies (Level d) n (f i))
    (v : ∀ i j, i < pow (plus d n) → j < pow (plus d n) → f i = f j → i = j) :
    Plane d n f := by
  let P := fun w => ∃ i, i < pow (plus d n) ∧ f i = w
  have p : Card P (pow (plus d n)) := Lists.card ⟨v,fun _ => Iff.rfl⟩ a
  have q := copy_count (P:=Level d) (fun i => levelD (Num.const _) i) (level_count d) n
  rw [pow,← stretch_assoc] at q
  have e : ∀ w, P w → Copies (Level d) n w := by
    rintro _ ⟨i,l,rfl⟩
    exact b i l
  exact ⟨v,fun w => ⟨same_card p q e w,e w⟩⟩

def project (f g : Fn M) (d n i : N M) :=
  index f (pow (plus d n)) (cp (pref d (lo (g i))) (pref n (hi (g i))))

theorem project_in (u : Inside f) (v : Inside g) (d n : N M) :
    Inside (project f g d n) := by
  let x := (FnV.fixed v).call (Num.norm (V.root M))
  exact graph_exists ((FnV.fixed (index_in u _)).call ((prefD d x.lo).cp (prefD n x.hi)))

theorem project_spec (a : Plane d n f) (g : Fn M) (i : N M) :
    project f g d n i < pow (plus d n) ∧
    f (project f g d n i) = cp (pref d (lo (g i))) (pref n (hi (g i))) :=
  a.recovers ⟨_,_,rfl,⟨_,rfl⟩,⟨_,rfl⟩⟩

end RR.Internal.Cubical
