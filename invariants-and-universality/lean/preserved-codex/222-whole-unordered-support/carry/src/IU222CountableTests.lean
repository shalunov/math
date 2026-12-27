import IU222MassOrder
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {F : N M → Real M → Prop} {P Q T : Real M → Prop} {a b : N M}

/-- The comparison is restricted to S on both sides. -/
def Weigh (S P Q : Real M → Prop) (a b : N M) :=
  MassLE (fun r => S r ∧ P r) (fun r => S r ∧ Q r) a b

theorem weighD (p : Region M P) (q : Region M Q)
    {S : Γ → Real M → Prop} (a b : N M)
    (d : D A.up.up.up.up (fun s => S s.1.1.1.1 (view M s.2))) :
    D A (fun t => Weigh (S t) P Q a b) := by
  let r := RV.view (V.last A.up.up.up)
  exact (ratioD (P:=fun t r => S t r ∧ P r) (Q:=fun t r => S t r ∧ Q r)
    (Num.const _) (Num.const _) (d.and (p r)) (d.and (q r))).neg

theorem weigh_empty (p : Region M P) (a b : N M) :
    Weigh (fun _ => False) P Q a b := by
  have h : Region M (fun r => False ∧ P r) :=
    fun r => (((r.v.eq r.v).neg).congr (fun _ => iff_of_false (fun t => t rfl) id)).and (p r)
  exact ratio_null h (fun k => by
    obtain ⟨t,m⟩ := mark_set (M:=M) (fun i _ => i < 0)
      ((Num.norm (V.root M)).lo.lt (Num.const _))
    refine ⟨t,(bound_iff _ _).mpr ?_,fun _ a => a.1.elim⟩
    intro j
    have z : ∀ i, ¬ IU821FO.Hit t k j i := by
      rintro _ ⟨_,_,_,_,v,_⟩
      exact lt0 _ ((m _ _).mp v)
    rw [charge,(Card.zero z).value,zero_stretch]; exact zle _)

theorem weigh_pair (ad : AD M) (p : Region M P) (q : Region M Q)
    {B C : Real M → Prop} (d : Region M B) (e : Region M C)
    (v : Weigh B P Q a b) (w : Weigh C P Q a b)
    (g : ∀ r, B r → C r → False) :
    Weigh (fun r => B r ∨ C r) P Q a b := by
  have t (S : Real M → Prop) :
      (fun r => (B r ∨ C r) ∧ S r) = (fun r => B r ∧ S r ∨ C r ∧ S r) := by
    funext r; exact propext or_and_right
  rw [Weigh,t,t Q]
  exact massLE_add ad (fun r => (d r).and (p r)) (fun r => (d r).and (q r))
    (fun r => (e r).and (p r)) (fun r => (e r).and (q r)) v w (fun r u t => g r u.1 t.1)

theorem weigh_approx (p : Region M P) (q : Region M Q) (t : Region M T)
    (l : ∀ k, ∃ A : Real M → Prop, Region M A ∧ Weigh A P Q a b ∧
      Thin (fun r => ¬(A r ↔ T r)) k) : Weigh T P Q a b := by
  apply massLE_approx (fun r => (t r).and (p r)) (fun r => (t r).and (q r))
  intro k
  obtain ⟨B,d,g,h⟩ := l k
  have e : Region M (fun r => ¬(B r ↔ T r)) := fun r => ((d r).iff (t r)).neg
  refine ⟨_,_,g,units_sub_error (fun r => (t r).and (p r))
    (fun r => (d r).and (p r)) e h ?_,
    units_sub_error (fun r => (d r).and (q r)) (fun r => (t r).and (q r)) e h ?_⟩
  · exact fun r v => if y : B r ↔ T r then .inl ⟨y.mpr v.1,v.2⟩ else .inr y
  exact fun r v => if y : B r ↔ T r then .inl ⟨y.mp v.1,v.2⟩ else .inr y

theorem weigh_union (ad : AD M) (p : Region M P) (q : Region M Q)
    (d : ChoiceDef M F) (v : ∀ i, Weigh (F i) P Q a b)
    (dis : ∀ i j r, F i r → F j r → i = j) :
    Weigh (fun r => ∃ i, F i r) P Q a b := by
  let T := fun n r => ∃ i, i < n ∧ F i r
  have t : ChoiceDef M T := by
    intro Γ A n r u w
    let i := Num.norm (V.last A)
    exact D.exN ((i.lt u.up).and (d i w.up))
  have h (n : N M) : Weigh (T n) P Q a b := by
    apply D.ind (r:=fun i => Weigh (T i) P Q a b) _ _ _ n
    · exact weighD p q (S:=fun s => T (asN M s)) a b
        (t (Num.norm (V.root _)).up.up.up.up (RV.view (V.last _)))
    · have z : T 0 = (fun _ => False) := by
        funext r; exact propext (iff_of_false (fun ⟨i,e,_⟩ => lt0 _ e) id)
      rw [z]; exact weigh_empty p _ _
    intro j ih
    have w : T (S j) = (fun r => T j r ∨ F j r) := by
      funext r; apply propext
      constructor
      · rintro ⟨i,l,z⟩
        rcases ltS.mp l with rfl|u
        · exact .inr z
        exact .inl ⟨_,u,z⟩
      rintro (⟨i,u,z⟩|z)
      · exact ⟨i,trans u (next _),z⟩
      exact ⟨j,next _,z⟩
    rw [w]
    exact weigh_pair ad p q (fun r => t (Num.const _) r)
      (fun r => d (Num.const _) r) ih (v _) (fun r ⟨i,e,t⟩ s => ne_of_lt e (dis _ _ r t s))
  have r : Region M (fun r => ∃ i, F i r) := by
    intro Γ A r y; exact D.exN (d (Num.norm (V.last _)) y.up)
  apply weigh_approx p q r
  intro k
  let D := fun j r => (∃ i, F i r) ∧ ¬T j r
  obtain ⟨j,u⟩ := shrink_to_empty (F:=D) ad (fun i y => (r y).and (t i y).neg)
    (fun _ _ l _ z => ⟨z.1,fun ⟨i,e,v⟩ => z.2 ⟨i,tll e l,v⟩⟩)
    (fun _ y => (y 0).1.elim (fun i z => (y (S i)).2 ⟨i,next _,z⟩)) k
  refine ⟨T j,fun y => t (Num.const _) y,h j,u.sub ?_⟩
  intro s z
  have l : T j s → ∃ i, F i s := fun ⟨i,_,u⟩ => ⟨i,u⟩
  exact ⟨byContradiction (fun g => z ⟨l,fun u => (g u).elim⟩),fun u => z (iff_of_true u (l u))⟩

end IU222FO.Decode
