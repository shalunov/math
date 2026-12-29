import RR.ModelCellFaces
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


def derivative (d l : N M) (P : N M → Prop) (x : N M) :=
  alt (limit d l) (fun y => Face d l x y ∧ P y)

def boundary (d l : N M) (P : N M → Prop) (x : N M) :=
  alt (limit d l) (fun y => Face d l y x ∧ P y)

theorem derivD {T : Γ → N M → Prop} (d l : N M) (v : Family A T) (u : Num A i) :
    D A (fun z => derivative d l (T z) (i z)) :=
  altD (T:=fun z y => Face d l (i z) y ∧ T z y) (Num.const _)
    ((faceD _ _ u.up (Num.norm (V.last _))).and v)

theorem deriv_pred (p : LocalPred M P) (d l : N M) : LocalPred M (derivative d l P) :=
  fun x => derivD (T:=fun _ => P) _ _ (p (Num.norm (V.last _))) x

theorem deriv_some (p : LocalPred M P) (e : derivative d l P x) :
    ∃ y, Face d l x y ∧ P y := by
  obtain ⟨y,_,h⟩ := alt_some (fun y => (faceD _ _ (Num.const _) y).and (p y)) e
  exact ⟨_,h⟩

theorem alt_guard (_p : LocalPred M P) (b : Prop) (n : N M) :
    alt n (fun y => b ∧ P y) ↔ b ∧ alt n P := by
  by_cases h : b
  · simp only [h,true_and]
  simp only [h,false_and]
  exact iff_of_false (fun t => by
    obtain ⟨_,_,v⟩ := alt_some (P:=fun _ => False) (fun _ => D.no _) t
    exact v) id

theorem square_zero (p : LocalPred M P) (d l x : N M) :
    ¬derivative d l (derivative d l P) x := by
  let T := fun y z => Face d l x y ∧ (Face d l y z ∧ P z)
  have v : SeqDef M T := fun y z =>
    (faceD _ _ (Num.const _) y).and ((faceD _ _ y z).and (p z))
  intro e
  have h : alt (limit d l) (fun y => alt (limit d l) (T y)) := by
    refine (alt_iff (P:=fun y => Face d l x y ∧ derivative d l P y)
      (fun y => (faceD _ _ (Num.const _) y).and (deriv_pred p d l y))
      (fun y => rowsD v y (Num.const _)) ?_).mp e
    exact fun y _ => (alt_guard (P:=fun z => Face d l y z ∧ P z)
      (fun z => (faceD _ _ (Num.const _) z).and (p z)) _ _).symm
  obtain ⟨z,_,a⟩ := alt_some (fun z => rowsD (F:=fun z y => T y z)
    (swapD v) z (Num.const _)) ((alt_swap v _ _).mp h)
  have f : LocalPred M (fun y => T y z) := fun y => v y (Num.const _)
  obtain ⟨y,_,⟨u,t,i,r⟩,⟨_,s,j,b⟩,w⟩ := alt_some f a
  obtain ⟨q,c,m,n⟩ := swap_face u s r b
  have ne : y ≠ q := by
    rintro rfl
    have e := (ends m.2.1).2
    exact excl (ends b.2.1).1 e
  apply alt_two f (cell_bound t) (cell_bound c) ne _ a
  intro y₀ _
  constructor
  · rintro ⟨⟨_,h,_,t₁⟩,⟨_,_,_,t₂⟩,_⟩
    exact two_faces r b m n t.1 c.1 h.1 t₁ t₂
  rintro (rfl|rfl)
  · exact ⟨⟨u,t,_,r⟩,⟨t,s,_,b⟩,w⟩
  exact ⟨⟨u,c,_,m⟩,⟨c,s,_,n⟩,w⟩

end RR.Internal.Cubical
