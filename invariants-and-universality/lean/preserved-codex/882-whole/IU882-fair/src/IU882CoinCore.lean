import IU882ConullBridge
import J821Walk
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}

def Null (P : Real M → Prop) := ∀ n, Thin P n

theorem conull (P : Real M → Prop) : Conull M P ↔ Null (fun x => ¬P x) :=
  Fair.code_iff P

theorem Null.sub (h : Null P) (f : ∀ x, T x → P x) : Null T :=
  fun n => (h n).sub f

theorem Null.either (h : Null P) (g : Null T) : Null (fun x => P x ∨ T x) :=
  fun n => (h (S n)).either (g (S n))

/-- The Solovay game applied to the domain predicate itself. -/
theorem closed_core (ad : AD M) (d : Region M P) (h : ¬Null P) :
    ∃ W : Real M, ¬Null (fun x => ¬OpenAt W 0 x) ∧ ∀ x, ¬OpenAt W 0 x → P x := by
  obtain ⟨k,e⟩ := not_forall.mp h
  obtain ⟨R,g⟩ := realize_relation (C M) (fun a _ => P (view M a))
    (d (RV.view (vFirst (V.root M))))
  have rel (a b : Real M) : Rel R a b ↔ P a := by
    have q := g a.v b.v ((C_spec _).mpr ⟨a,rfl⟩) ((C_spec _).mpr ⟨b,rfl⟩)
    rw [view_eq] at q
    exact q
  rcases solovay_determined ad R (blank M) k with ⟨s,hs,v⟩|⟨s,hs,v⟩
  · obtain ⟨G,W,l,f⟩ := positive_core ad hs (finite_avoidance hs v)
    refine ⟨W,fun u => (large_iff _ _).mp l (u _),fun a ha => ?_⟩
    obtain ⟨p,b⟩ := f a ha
    have i := I_correct hs v (reply_in hs k G a) (walk_safe hs p b)
    rw [walk_input hs p b] at i
    exact (rel _ _).mp i.2.1
  obtain ⟨U,u⟩ := danger_code hs
  exfalso
  refine e ⟨U,danger_bound hs v u,fun a ha => ?_⟩
  have p := paired_in a a
  apply byContradiction; intro bad
  apply v _ _ p (runII_in hs p) (playsII hs p)
  intro _
  rw [(paired_eq a a).1,(paired_eq a a).2]
  exact ⟨fun ⟨_,t,_⟩ => M.empty_spec _ t,(rel _ _).mpr ha,
    fun i ⟨w,m,c⟩ => bad ⟨w,(u _ _).mpr ⟨i,a,a,m⟩,c⟩⟩
end IU882.Coin
