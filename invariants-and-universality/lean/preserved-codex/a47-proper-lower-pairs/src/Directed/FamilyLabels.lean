import Directed.FamilySlice
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Labels
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}
variable {D : Real M → Prop} {F : Real M → Real M}

theorem singleton_result (g : DegreeMap J) (p : SliceResult (point J) B) :
    (∃ y, AE (fun x => J (join B x) = degree y)) ∨
      AE (fun x => ∃ y, J (join B x) = degree y ∧ TLe (join B x) y) := by
  obtain ⟨K,u,r⟩ := p
  by_cases t : ∃ d, M.mem d K
  · obtain ⟨d,h⟩ := t
    obtain ⟨x,a⟩ := u.2.1.exists_mem
    obtain ⟨y,b⟩ := g.2.1 (join B x)
    have e := (point_mem _).mp (a _ h)
    exact .inl ⟨y,u.2.1.mono fun _ w =>
      ((point_mem _).mp (w _ h)).symm.trans (e.trans b)⟩
  apply Or.inr
  apply r.mono
  intro x v
  obtain ⟨y,h⟩ := g.2.1 (join B x)
  exact ⟨y,h,v y ((point_mem _).mpr h.symm) fun l => t ⟨_,l⟩⟩

theorem singleton_rows (h : Field (fun x => (F x).v))
    (d : Region M D) (a : AE D)
    (v : ∀ x y, D x → D y → degree (join B x) = degree (join B y) →
      degree (F x) = degree (F y)) :
    Rows B (S 0) (fun x => repeatRow (F x)) D := by
  refine ⟨field_of_def (fun x => repeatD (h.graph x)),d,a,?_,?_⟩
  · intro _ _ i l j m _
    exact anti (ll (ltS.mp l) (zle _)) (ll (ltS.mp m) (zle _))
  intro x y u w e i l
  exact ⟨i,l,by rw [repeated,repeated];exact v x y u w e⟩

theorem singleton_diffuse (h : ∀ Y, AE (fun x => degree (F x) ≠ degree Y)) :
    Diffuse (S 0) (fun x => repeatRow (F x)) := by
  intro d
  by_cases v : ∃ Y : Real M, d = degree Y
  · obtain ⟨Y,rfl⟩ := v
    exact (h Y).mono fun x w i _ => by rw [repeated];exact w
  apply (random_ae (view M d)).mono
  intro x _ i _ t
  exact v ⟨_,t.symm⟩

/-- The existing directed label obstruction really is a one-row
diffuse analytic instance, with all masks failing in the same order. -/
theorem mask_rows (w : MaskFailure B) :
    ∃ (F : Real M → Real M) (C E : Real M), Field (fun x => (F x).v) ∧
      (∀ x, Reads C x (F x)) ∧ Small E ∧
      let L := fun x => ¬AllOpen E x
      let T := fun x => repeatRow (F x)
      Rows B (S 0) T L ∧ Diffuse (S 0) T ∧ AE (Fails B (S 0) T L) := by
  obtain ⟨F,C,E,l,t,e,p,q,a⟩ := w
  have d : Region M (fun x => ¬AllOpen E x) :=
    fun x => (allOpenD (RV.const E) x).neg
  refine ⟨F,C,E,l,t,e,singleton_rows l d (a.mono fun _ y => y.1) p,singleton_diffuse q,?_⟩
  apply a.mono
  rintro x ⟨u,h⟩
  refine ⟨u,0,next _,fun c z => ?_⟩
  obtain ⟨m,o,r,s⟩ := h c z
  refine ⟨m,0,next _,?_,fun _ b _ => anti (ltS.mp b) (zle _),?_,?_⟩
  · rwa [repeated,repeated]
  · rwa [repeated,repeated]
  rwa [repeated,repeated]

end Labels

end Directed
