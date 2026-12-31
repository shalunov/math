import CohenInternal.Rectangle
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

theorem category_intersects {P : M.obj → Real M → Prop} (l : EndsCL W n U)
    (h : Rectangle W n (hi e) (fun T => Typical (look (hi e) n) (P T)))
    (u : Accepted U (S n) p e A) :
    ∃ T g, P T g ∧ Hits p (graph (join (bank A T n n) g)) e := by
  obtain ⟨s,b,d,a⟩ := accepted_gates u
  obtain ⟨T,t,y⟩ := rectangle_meets h s A (l.gates d (.inr (next n))) a
  have w := (d n (next n)).meets (P₁:=P T) y ⟨fun z => (l.2.1 z).elim,fun _ => t⟩
  obtain ⟨g,r,o⟩ := w
  exact ⟨T,g,r,(b _).mp o⟩

theorem mix_intersects {P : M.obj → Real M → Real M → Prop} (l : EndsCL W n U)
    (h : Rectangle W n (hi e) (fun T =>
      Typical (look (hi e) n) (fun g => Many (look (hi e) (S n)) (P T g))))
    (u : Accepted U (S (S n)) p e A) :
    ∃ T g r, P T g r ∧ Hits p (graph (join (join (bank A T n n) g) r)) e := by
  obtain ⟨s,b,d,a⟩ := accepted_gates u
  have v := IU823FO.trans (next n) (next _)
  obtain ⟨T,t,y⟩ := rectangle_meets h s A (l.gates d (.inr v)) a
  obtain ⟨g,r,o⟩ := (d n v).meets (P₁:=fun g => Many (look (hi e) (S n)) (P T g))
    y ⟨fun z => (l.2.1 z).elim,fun _ => t⟩
  obtain ⟨x,c,k⟩ := (d (S n) (next _)).meets (P₁:=P T g) o
    ⟨fun _ => r,fun z => (z l.2.2).elim⟩
  exact ⟨T,g,x,c,(b _).mp k⟩

def CatEscape (A : Real M) (n e : N M) (r d : Op M) (j : N M) (T : M.obj) (g : Real M) :=
  CatFailure e A (bank A T n n) g ∧ Escapes A r d j (join (bank A T n n) g)

def MixEscape (A : Real M) (n e : N M) (r d : Op M) (j : N M) (T : M.obj) (g x : Real M) :=
  MixFailure e A (bank A T n n) g x ∧ Escapes A r d j (join (join (bank A T n n) g) x)

theorem cat_no_table {r d : Op M} (a : EndsCL W n U) (h : SearchSpec A U (S n) r d)
    (l : Rectangle W n w (fun T => Typical (look w n) (CatEscape A n e r d j T))) :
    ¬∃ t, Accepted U (S n) r (cp (cp j t) w) A := by
  intro v
  obtain ⟨z,u⟩ := (h j w).2.mp v
  have b := (h j w).1 z u
  obtain ⟨_,_,⟨_,f⟩,m⟩ := category_intersects (P:=CatEscape A n e r d j) a
    (by simpa only [hi_cp] using l) b
  exact f _ _ u m

theorem mix_no_table {r d : Op M} (a : EndsCL W n U) (h : SearchSpec A U (S (S n)) r d)
    (l : Rectangle W n w (fun T => Typical (look w n)
      (fun g => Many (look w (S n)) (MixEscape A n e r d j T g)))) :
    ¬∃ t, Accepted U (S (S n)) r (cp (cp j t) w) A := by
  intro v
  obtain ⟨z,u⟩ := (h j w).2.mp v
  have b := (h j w).1 z u
  obtain ⟨_,_,_,⟨_,f⟩,m⟩ := mix_intersects (P:=MixEscape A n e r d j) a
    (by simpa only [hi_cp] using l) b
  exact f _ _ u m

end CohenWords.Internal
