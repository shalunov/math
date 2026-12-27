import IU222NoSplit
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T : N M → Real M → N M} {P : N M → Real M → Prop}

def Occupies (n : N M) (T : N M → Real M → N M) (P : N M → Real M → Prop)
    (j : N M) (r : Real M) :=
  ∃ i, i < n ∧ Within T P j i r

theorem occupiesD (n : N M) (h : Indices M T) (p : ChoiceDef M P) :
    ChoiceDef M (Occupies n T P) := by
  intro Γ A j r v e
  let i := Num.norm (V.last A)
  exact D.exN ((i.lt (Num.const _)).and (((h i e.up).eq v.up).and (p i e.up)))

def Definite (n : N M) (T : N M → Real M → N M) (P : N M → Real M → Prop) (j : N M) :=
  Vanishes (fun r => ¬Occupies n T P j r)

theorem definiteD (n : N M) (h : Indices M T) (p : ChoiceDef M P) :
    LocalPred M (Definite n T P) := by
  intro Γ A j v
  apply D.allN
  apply thinD (Num.norm (V.last A))
  exact (occupiesD n h p v.up.up.up (RV.view (V.last A.up.up))).neg

theorem decision (ad : AD M) (o : Obstruction x n G C E)
    (h : FixedIndex G E n b d T) (u : AE M (HitsAll T n k))
    (w : ¬ Achieved G E n b d (S k)) (p : FixedFace G E n b d P) (j : N M) :
    AE M (fun r => ∀ i, i < n → T i r = j → (P i r ↔ Definite n T P j)) := by
  have r : Region M (Occupies n T P j) := fun t => occupiesD _ h.1 p.coded (Num.const _) t
  have d := within_fix h p j
  rcases face_law ad o d with y|y
  · have v : Definite n T P j := (raw_law ad r).mp y
    rcases face_law ad o (within_fix h (opposite_face p) j) with m|m
    · apply False.elim
      apply no_extend ad h u w d y
      apply m.imp
      rintro s ⟨a,e,l,z⟩ i _ ⟨t,_⟩ _
      exact ⟨a,e,l.trans t.symm,fun f => z f.2⟩
    exact m.imp fun _ l i e t => ⟨fun _ => v,
      fun _ => not_not.mp (fun b => l ⟨i,e,t,b⟩)⟩
  have z : ¬Definite n T P j := by
    intro v
    obtain ⟨_,g,f⟩ := (y.both ((raw_law ad r).mpr v)).choose
    exact g f
  exact y.imp (fun _ l i e t => ⟨fun a => (l ⟨i,e,t,a⟩).elim,fun a => (z a).elim⟩)

theorem classifies (ad : AD M) (o : Obstruction x n G C E)
    (h : FixedIndex G E n b d T) (u : AE M (HitsAll T n k))
    (w : ¬ Achieved G E n b d (S k)) (p : FixedFace G E n b d P) :
    ∃ H, LocalPred M H ∧ AE M (fun r => ∀ i, i < n → (P i r ↔ H (T i r))) := by
  let H := Definite n T P
  have v : LocalPred M H := definiteD n h.1 p.coded
  refine ⟨H,v,?_⟩
  let Q := fun j r => ∀ i, i < n → T i r = j → (P i r ↔ H j)
  have q : ChoiceDef M Q := by
    intro Γ A j r a e
    let i := Num.norm (V.last A)
    exact D.allN ((i.lt (Num.const _)).imp (((h.1 i e.up).eq a.up).imp
      ((p.coded i e.up).iff (v a.up))))
  exact (codes_ae ad q (decision ad o h u w p)).imp fun r g i t => g (T i r) i t rfl

end Directions
end IU222FO.Decode
