import CohenInternal.Category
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

/-- Degree comparison and the fair split are extensionally the relations
Below and Base of the internal predecessor theorem, with the same witnesses. -/
def LeD (x y : M.obj) := ∃ X Y : Real M, degree X = x ∧ degree Y = y ∧ TLe X Y
def Split (a x y : M.obj) := LeD (M:=M) a y ∧
  ∃ V S : Real M, degree V = y ∧ MartinLof V S ∧ degree (join V S) = x
def Fair (a x : M.obj) := ∃ y, Split (M:=M) a x y
def Old (a x y : M.obj) := LeD (M:=M) y x ∧ Fair (M:=M) a y

def Edge (a x y : M.obj) :=
  (Split (M:=M) a x y ∧ ∀ z, Split (M:=M) a x z → LeD (M:=M) y z) ∨
  (¬Fair (M:=M) a x ∧
    ((Old (M:=M) a x y ∧ ∀ z, Old (M:=M) a x z → LeD (M:=M) z y) ∨
      (y = a ∧ ¬∃ z, Old (M:=M) a x z)))

theorem leD (x : V C F) (y : V C H₀) : D C (fun v => LeD (M:=M) (F v) (H₀ v)) := by
  apply D.exR
  apply D.exR
  let a := (RV.view (V.last C)).up
  let b := RV.view (V.last C.up)
  exact ((V.degree a).eq x.up.up).and (((V.degree b).eq y.up.up).and (D.TLe a b))

theorem splitD (a : V C F) (x : V C H₀) (y : V C K) :
    D C (fun v => Split (M:=M) (F v) (H₀ v) (K v)) := by
  apply D.and (leD a y)
  apply D.exR
  apply D.exR
  let u := (RV.view (V.last C)).up
  let v := RV.view (V.last C.up)
  exact ((V.degree u).eq y.up.up).and ((mlD u v).and ((V.degree (u.join v)).eq x.up.up))

theorem fairD (a : V C F) (x : V C H₀) :
    D C (fun v => Fair (M:=M) (F v) (H₀ v)) :=
  D.ex (splitD a.up x.up (V.last C))

theorem oldD (a : V C F) (x : V C H₀) (y : V C K) :
    D C (fun v => Old (M:=M) (F v) (H₀ v) (K v)) :=
  (leD y x).and (fairD a y)

theorem edgeD (a : V C F) (x : V C H₀) (y : V C K) :
    D C (fun v => Edge (M:=M) (F v) (H₀ v) (K v)) := by
  apply D.or
  · apply D.and (splitD a x y)
    apply D.all
    exact (splitD a.up x.up (V.last C)).imp (leD y.up (V.last C))
  apply D.and (fairD a x).neg
  apply D.or
  · apply D.and (oldD a x y)
    apply D.all
    exact (oldD a.up x.up (V.last C)).imp (leD (V.last C) y.up)
  apply D.and (y.eq a)
  apply D.neg
  apply D.ex
  exact oldD a.up x.up (V.last C)

theorem below_names : LeD (M:=M) (degree X) (degree Y) ↔ TLe X Y := by
  constructor
  · rintro ⟨U,V,a,b,t⟩
    exact ((degree_eq _ _).mp a).2.trans (t.trans ((degree_eq _ _).mp b).1)
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem le_anti (u : LeD (M:=M) y₀ z₀) (v : LeD (M:=M) z₀ y₀) : y₀ = z₀ := by
  obtain ⟨X,Y,rfl,rfl,h⟩ := u
  exact (degree_eq _ _).mpr ⟨h,below_names.mp v⟩

theorem edge_unique (p : Edge (M:=M) a₀ x₀ y₀) (q : Edge (M:=M) a₀ x₀ z₀) :
    y₀ = z₀ := by
  rcases p with ⟨h,t⟩|⟨h,t⟩ <;> rcases q with ⟨b,d⟩|⟨b,d⟩
  · exact le_anti (t _ b) (d _ h)
  · exact (b ⟨_,h⟩).elim
  · exact (h ⟨_,b⟩).elim
  rcases t with ⟨u,f⟩|⟨u,f⟩ <;> rcases d with ⟨v,g⟩|⟨v,g⟩
  · exact le_anti (g _ u) (f _ v)
  · exact (g ⟨_,u⟩).elim
  · exact (f ⟨_,v⟩).elim
  exact u.trans v.symm

end CohenWords.Internal
