import FirstJump.Prescribed.Rows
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

open RR.Internal (OnCone DegreeMap Raises RandomBelow ADTheorem)

def Between (F : Real M → M.obj) (x : Real M) :=
  ∃ z, F x = degree z ∧ TLe x z ∧ TLe z (jump x)

def ADInterval : Prop :=
  ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj, DegreeMap F →
    OnCone (Between F) → OnCone (fun x => F x = degree x) ∨
      OnCone (fun x => F x = degree (jump x))

def StrictInterval (F : Real M → M.obj) :=
  OnCone (fun x => ∃ z, F x = degree z ∧ TLe x z ∧ ¬ TLe z x ∧ TLe z (jump x))

def Below (F : Real M → M.obj) (x r : Real M) := ∃ u, F x = degree u ∧ TLe r u

def Coincidence (b : Real M) (A : N M → Real M) (e : N M) :=
  ∃ s, e ≤ s ∧ Matches b (A s) e

def ConstantApprox (b x r : Real M) :=
  ∃ A : N M → Real M, (∀ s, A s = r) ∧
    Computes (bit x) (fun i => bit (A (lo i)) (hi i)) ∧
    Bounded (Coincidence b A) ∧ Card (Coincidence b A) (count (Coincidence b A))

theorem constant_local (b r : Real M) : LocalPred M (Coincidence b (fun _ => r)) := by
  intro Γ A I i
  have q : D A (fun z => Matches b r (I z)) := by
    apply D.allN
    let j := Num.norm (V.last A)
    exact (j.lt i.up).imp (Finite.outD b i.up j (bitD (RV.const r) j))
  exact q.congr fun _ => ⟨fun h => ⟨_,refl _,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem constant_approx (l : TLe b y) (u : MartinLof y r) (v : TLe r x) :
    ConstantApprox b x r := by
  obtain ⟨N,d⟩ := finite_matches l u
  have bound : Bounded (Coincidence b (fun _ => r)) := by
    refine ⟨N,?_⟩
    rintro e ⟨s,_,h⟩
    exact (split_lt e N).resolve_right fun a => d e a h
  exact ⟨fun _ => r,fun _ => rfl,Computes.ap v ident.right,bound,counted (constant_local _ _) bound⟩

def Conclusion (F : Real M → M.obj) (b y g : Real M) :=
  Generic b g ∧ TLe (jump (join b g)) (join (jump b) g) ∧ TLe (join (jump b) g) (join y g) ∧
  ∀ r, MartinLof (join b g) r → Below F (join b g) r →
    TLe r (join y g) ∧ ConstantApprox b (join y g) r

theorem pointwise {F : Real M → M.obj}
    (u : TLe b y) (v : TLe (jump b) y)
    (w : ∀ r, Below F (join b g) r → TLe r (jump (join b g)))
    (p : Prescribed (jump y) g) : Conclusion F b y g := by
  have d := prescribed_generic u p
  have e := generic_jump d
  have q := join_le (v.trans (join_l y g)) (join_r y g)
  refine ⟨d,e,q,fun r ml l => ?_⟩
  have t := ((w r l).trans e).trans q
  exact ⟨t,constant_approx (join_l _ _) ml t⟩

theorem jump_cone (iv : ADInterval.{u}) (ad : AD M) (dc : DC M)
    {F : Real M → M.obj} (hf : DegreeMap F) (h : StrictInterval F) :
    OnCone (fun x => F x = degree (jump x)) := by
  obtain ⟨a,v⟩ := h
  have t : OnCone (Between F) := by
    refine ⟨a,fun x l => ?_⟩
    obtain ⟨y,e,f,_,z⟩ := v x l
    exact ⟨y,e,f,z⟩
  rcases iv M ad dc F hf t with ⟨c,s⟩|q
  · obtain ⟨y,e,_,f,_⟩ := v (join a c) (join_l _ _)
    exact (f ((degree_eq _ _).mp (e.symm.trans (s _ (join_r _ _)))).1).elim
  exact q

theorem consequence (iv : ADInterval.{u}) (ad : AD M) (dc : DC M)
    {F : Real M → M.obj} (hf : DegreeMap F) (h : StrictInterval F) :
    OnCone (fun b => ∀ y, F b = degree y →
      ∀ g, Prescribed (jump y) g → Conclusion F b y g) := by
  obtain ⟨a,u⟩ := jump_cone iv ad dc hf h
  obtain ⟨c,v⟩ := h
  refine ⟨join a c,fun b l y t g p => ?_⟩
  have z := (join_r a c).trans l
  obtain ⟨s,i,d,_,_⟩ := v b z
  have f := d.trans ((degree_eq _ _).mp (i.symm.trans t)).1
  have k := ((degree_eq _ _).mp ((u b ((join_l a c).trans l)).symm.trans t)).1
  apply pointwise f k _ p
  obtain ⟨w,e,_,_,d⟩ := v (join b g) (z.trans (join_l _ _))
  rintro r ⟨x,o,r'⟩
  exact (r'.trans ((degree_eq _ _).mp (o.symm.trans e)).1).trans d

theorem with_random (iv : ADInterval.{u}) (rr : ADTheorem.{u}) (ad : AD M) (dc : DC M)
    {F : Real M → M.obj} (hf : DegreeMap F) (h : StrictInterval F) :
    OnCone (fun b => ∀ y, F b = degree y →
      ∀ g, Prescribed (jump y) g → Conclusion F b y g ∧ RandomBelow F (join b g)) := by
  obtain ⟨a,p⟩ := consequence iv ad dc hf h
  obtain ⟨d,z⟩ := h
  have l : OnCone (Raises F) := by
    refine ⟨d,fun x t => ?_⟩
    obtain ⟨w,e,u,r,_⟩ := z x t
    exact ⟨w,e,u,r⟩
  obtain ⟨c,q⟩ := (rr M ad dc F hf l).1
  exact ⟨join a c,fun b h y t g s =>
    ⟨p b ((join_l a c).trans h) y t g s,q _ (((join_r a c).trans h).trans (join_l b g))⟩⟩

end FirstJump.Prescribed.Internal
