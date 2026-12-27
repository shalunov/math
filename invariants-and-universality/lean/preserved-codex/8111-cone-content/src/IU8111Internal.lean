import IU8111DC
import IU8111Mass

/-! Satisfaction and internal dyadic cuts. In addition to the assertion
with quantifiers over M, construct the actual real coding the common
value and a formula with free family variable in the membership language. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


variable {f : Γ → M.obj}
theorem existsPC {R : Γ → Fn M → Prop} (u : RV A x)
    (e : D A.up (fun z => R z.1 (val M z.2))) :
    D A (fun z => ∃ t, Computes (bit (x z)) t ∧ R z t) := by
  have d := D.ex (r:=fun a g => Computes (bit (x a)) (val M g) ∧ R a (val M g))
    ((D.comp u.up.bit (FnV.rd (V.last A))).and e)
  apply d.congr
  intro a
  refine ⟨fun ⟨_,p⟩ => ⟨_,p⟩,?_⟩
  rintro ⟨t,h,p⟩
  exact ⟨graphOf t,by rw [h.1.graph.fun_eq]; exact ⟨h,p⟩⟩

theorem admD (h : RV A x) (v : RV A y) :
    D A (fun z => Admissible (x z) (y z)) := by
  apply D.and
  · apply existsPC h
    apply D.allN
    let n := Num.norm (V.last A.up)
    let m := Num.val (V.last A).up n
    exact (tableD v.up.up n m.lo).and (m.hi.eq (chargeD v.up.up (Num.const _) n))
  · apply existsPC h
    apply D.allN
    let n := Num.norm (V.last A.up)
    exact digitD v.up.up n (Num.val (V.last A).up n)

theorem coversVar (w : V A f) (u : RV A x) (h : RV A y) :
    D A (fun z => Covers M (f z) (x z) (y z)) := by
  apply D.allR
  let r := RV.view (V.last A)
  exact (((V.degree u.up).ord r.v).mem w.up).imp (openD h.up (Num.const _) r)

theorem outerVar (w : V A f) (p : Num A i) (q : Num A j) :
    D A (fun z => OuterCap M (f z) (i z) (j z)) := by
  apply D.exR; apply D.exR
  let r := RV.view (V.last A.up)
  apply D.and _ (capD r p.up.up q.up.up)
  apply D.allR
  let x := RV.view (V.last A.up.up)
  exact (D.TLe (RV.view (V.last A)).up.up x).imp (coversVar w.up.up.up x r.up)

theorem localVar (w : V A f) (h : RV A x) (p : Num A i) (q : Num A j) :
    D A (fun z => LocalCap M (f z) (x z) (i z) (j z)) := by
  apply D.exR
  let r := RV.view (V.last A)
  exact (coversVar w.up h.up r).and ((admD h.up r).and (capD r p.up q.up))

theorem deltaD (w : V A f) (p : Num A i) (q : Num A j) :
    D A (fun z => Delta M (f z) (i z) (j z)) := by
  apply D.exN; apply D.exN
  let d := (Num.norm (V.last A)).up
  let b := Num.norm (V.last A.up)
  exact (b.lt (stretchD q.up.up d)).and (outerVar w.up.up (p.up.up.add d) b)

theorem contentD (w : V A f) (h : RV A x) (p : Num A i) (q : Num A j) :
    D A (fun z => Content M (f z) (x z) (i z) (j z)) := by
  simp only [content_iff]
  apply D.exN; apply D.exN
  let d := (Num.norm (V.last A)).up
  let b := Num.norm (V.last A.up)
  exact (b.lt (stretchD q.up.up d)).and
    (localVar w.up.up h.up.up (p.up.up.add d) b)

def Law (M : Model.{u}) (F : M.obj) :=
  ∃ c : Real M, ∀ b, TLe c b → ∀ k a, Content M F b k a ↔ Delta M F k a

theorem lawD (w : V A f) : D A (fun z => Law M (f z)) := by
  apply D.exR; apply D.allR
  let b := RV.view (V.last A.up)
  apply D.imp (D.TLe (RV.view (V.last A)).up b)
  apply D.allN; apply D.allN
  let n := (Num.norm (V.last A.up.up)).up
  let m := Num.norm (V.last A.up.up.up)
  exact (contentD w.up.up.up.up b.up.up n m).iff (deltaD w.up.up.up.up n m)

theorem law_formula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ F,
      φ.holds M.mem (push F s) ↔ Law M F :=
  D.formula (lawD (V.root M))

def HasCut (r : Real M) (P : N M → N M → Prop) :=
  ∀ k a, Mark r k a ↔ P k a

theorem internal_delta (M : Model.{u}) (F : M.obj) :
    ∃ r : Real M, HasCut r (Delta M F) :=
  mark_set _ (deltaD (V.const F) (Num.norm (V.root M)).lo (Num.norm (V.root M)).hi)

theorem internal_content (M : Model.{u}) (F : M.obj) (b : Real M) :
    ∃ r : Real M, HasCut r (Content M F b) :=
  mark_set _ (contentD (V.const F) (RV.const b) (Num.norm (V.root M)).lo
    (Num.norm (V.root M)).hi)

theorem degree_invariance (F : M.obj) {b c : Real M} (e : degree b = degree c)
    (k a : N M) : Content M F b k a ↔ Content M F c k a := by
  rw [content_iff,content_iff]
  obtain ⟨l,r⟩ := (degree_eq _ _).mp e
  constructor
  · rintro ⟨j,u,v,U,h,t,w⟩
    refine ⟨j,u,v,U,?_,admissible_mono t l,w⟩
    unfold Covers Member at *
    rwa [← e]
  rintro ⟨j,u,v,U,h,t,w⟩
  refine ⟨j,u,v,U,?_,admissible_mono t r,w⟩
  unfold Covers Member at *
  rwa [e]

theorem common_value {F : M.obj} (h : Equality M F) :
    ∃ r : Real M, HasCut r (Delta M F) ∧
      ∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M F b) := by
  obtain ⟨r,d⟩ := internal_delta M F
  obtain ⟨c,v⟩ := h
  exact ⟨r,d,c,fun b l k a => (d k a).trans
    ((v b l k a).symm.trans (content_iff _ _ _ _).symm)⟩

theorem extensional_law {F : M.obj} (h : Equality M F) : Law M F := by
  obtain ⟨c,w⟩ := h
  exact ⟨c,fun b t k a => (content_iff _ _ _ _).trans (w b t k a)⟩

/-- §8.11.1, first printed assertion with a single actual internal
cut for the common value, for every internal family of subsets. -/
theorem cone_content_internal_ad (M : Model.{u}) (ad : AD M) (F : M.obj) :
    ∃ r : Real M, HasCut r (Delta M F) ∧
      ∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M F b) :=
  common_value (cone_content_ad M ad F)

theorem cone_content_internal_dc_upper (M : Model.{u}) (dc : DC M) (F : M.obj) :
    ∃ c : Real M, ∀ b, TLe c b → ∀ k a, Delta M F k a → Content M F b k a := by
  obtain ⟨c,w⟩ := cone_upper_dc M dc F
  exact ⟨c,fun b t k a d => (content_iff _ _ _ _).mpr (w b t k a d)⟩

end IU8111
