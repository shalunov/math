import FirstJump.Prescribed.Model
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Prescribed.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {o a c : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {P Q : N M → Prop}

def DenseOpens (z g : Real M) :=
  ∀ p W, Computes (bit z) p → Enumerates p W → Dense W → AllOpen W g

def OneGeneric (b g : Real M) :=
  ∀ p W, Computes (bit b) p → Enumerates p W → ∀ j,
    OpenAt W j g ∨ ∃ n, ∀ x, Agree g x n → ¬ OpenAt W j x

def repeatOpen (P : N M → Prop) (u : N M) :=
  if P (cp (lo (hi u)) (hi (hi u))) then cp 1 (lo (hi u)) else 0

theorem repeatPC (h : Check o P) : Computes o (repeatOpen P) :=
  (h.pre (ident.right.left.pair ident.right.right)).choose ((kon 1).pair ident.right.left) (kon 0)

theorem native_open {W : Real M} (h : Enumerates (repeatOpen P) W) (x : Real M) (j : N M) :
    OpenAt W j x ↔ Meets P x := by
  constructor
  · rintro ⟨w,l,r⟩
    obtain ⟨t,u⟩ := (h _ _).mp l
    simp only [repeatOpen,hi_cp] at u
    split at u
    · rename_i g
      obtain rfl := (cp_inj u).2
      exact ⟨_,_,r,g⟩
    exact (tagged_ne _ u).elim
  rintro ⟨w,t,r,g⟩
  refine ⟨w,(h _ _).mpr ⟨cp w t,?_⟩,r⟩
  simp only [repeatOpen,lo_cp,hi_cp,ite_eq_left g]

theorem dense_input (h : DenseOpens y g) : Prescribed y g := by
  intro P p e
  obtain ⟨W,r⟩ := represents (repeatPC p).1
  have u : Dense W := by
    intro j w
    obtain ⟨x,l,t⟩ := e w
    exact ⟨x,l,(native_open r _ _).mpr t⟩
  exact (native_open r g 0).mp (h _ _ (repeatPC p) r u 0)

theorem genuine (h : Generic b g) : OneGeneric b g := by
  intro p W u l j
  let P := fun z => p (cp j (hi z)) = cp 1 (lo z)
  have t : Check (bit b) P :=
    Check.eq (u.ap ((kon j).pair ident.right)) ((kon 1).pair ident.left)
  have e (x : Real M) : OpenAt W j x ↔ Meets P x := by
    constructor
    · rintro ⟨w,m,q⟩
      obtain ⟨i,r⟩ := (l _ _).mp m
      exact ⟨w,i,q,by simp only [P,lo_cp,hi_cp,r]⟩
    rintro ⟨w,i,q,r⟩
    simp only [P,lo_cp,hi_cp] at r
    exact ⟨w,(l _ _).mpr ⟨i,r⟩,q⟩
  rcases h P t with z|⟨w,k,a⟩
  · exact .inl ((e _).mpr z)
  exact .inr ⟨lo w,fun x r m => a x (k.transfer r) ((e x).mp m)⟩

theorem section_seven (iv : ADInterval.{u}) (ad : AD M) (dc : DC M)
    {F : Real M → M.obj} (hf : RR.Internal.DegreeMap F) (h : StrictInterval F) :
    RR.Internal.OnCone (fun b => ∀ y, F b = degree y →
      ∀ g, DenseOpens (jump y) g → OneGeneric b g ∧ Conclusion F b y g) := by
  obtain ⟨a,u⟩ := consequence iv ad dc hf h
  refine ⟨a,fun b l y t g p => ?_⟩
  have z := u b l y t g (dense_input p)
  exact ⟨genuine z.1,z⟩

end FirstJump.Prescribed.Internal
