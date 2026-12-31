import CohenInternal.Baire
import RR.ModelConsumerOpenMass
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

/-- A clopen subset of an open cover cannot cost more than the cover. -/
theorem clopen_le (d : Region M P₁) (l : Local m P₁) (h : Bound U k)
    (v : ∀ r, P₁ r → OpenAt U k r) : stretch (size P₁ m) k ≤ pow m := by
  let w := (Num.norm (V.root M)).hi
  obtain ⟨B,b⟩ := mark_set (fun _ u => lo u = m ∧ P₁ (sample u))
    ((w.lo.eq (Num.const _)).and (d (sampleD w)))
  have e (r) : stage B 0 m r ↔ P₁ r := by
    constructor
    · rintro ⟨u,_,a,g⟩
      obtain ⟨q,s⟩ := (b _ _).mp a
      apply l _ _ _ s
      rw [← q];exact (sample_mem _).same g
    intro s
    have t : lo (Cyl r m) = m := by rw [Cyl,lo_tab]
    exact ⟨_,.inl t,(b _ _).mpr ⟨t,l _ _ (agreeCyl (sample_mem _)) s⟩,own r m⟩
  obtain ⟨n,t⟩ := OpenMass.covering (fun x u => v _ ((e x).mp u))
  have a := size_mono d (stageR U k (plus m n)) (plus m n)
    (fun x u => stage_mono (leQ m n) x (t x ((e x).mpr u)))
  rw [size_scale d l] at a
  have z := ll (stretch_mono k a) ((bound_iff _ _).mp h (plus m n))
  rw [stretch_swap,pow,stretch_assoc] at z
  exact cancel_stretch z

/-- The weaker half bound suffices for intersection. -/
def Many (u : N M) (P : Real M → Prop) :=
  Thin (fun r => InCyl r u ∧ ¬P r) (S (lo u))

def Typical (u : N M) (P : Real M → Prop) :=
  Usually (fun r => InCyl r u → P r)

theorem Majority.meets (h : Majority w P₁) (v : Many w Q₁) : ∃ r, P₁ r ∧ Q₁ r := by
  obtain ⟨m,F,d,l,g,c⟩ := h
  obtain ⟨U,a,b⟩ := v
  apply byContradiction
  intro e
  have t := clopen_le d l a fun r u => b r ⟨(g r u).1,fun y => e ⟨r,(g r u).2,y⟩⟩
  exact ir _ (tll c t)

theorem typical_meets (p : Op M) (i : N M)
    (h : ∃ r, InCyl r w ∧ Hits p (graph (join B r)) i) (t : Typical w P₁) :
    ∃ r, P₁ r ∧ Hits p (graph (join B r)) i := by
  obtain ⟨r,u,v⟩ := h
  obtain ⟨d,l,k⟩ := child_complete _ _ u v
  obtain ⟨D₀,a,g⟩ := t
  obtain ⟨s,b,f⟩ := dense_meets a (Cyl r d)
  obtain ⟨z,q⟩ := child_sound (k _ (refl _)) l b
  exact ⟨s,g _ f z,q⟩

end CohenWords.Internal
