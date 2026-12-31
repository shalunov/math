import MartinLR.Hyp.Fixed
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

open RR.Internal
variable {o : Real M}

theorem hyp_mono (x y b : Real M) (a : TLe x y) (p : HYP x b) : HYP y b := by
  obtain ⟨o,v,h,t⟩ := p
  exact ⟨o,v.trans a,h,t.trans (hierarchy_mono h a (v.trans a))⟩

theorem hyp_inv (x y b : Real M) (e : degree x = degree y) (p : HYP x b) : HYP y b :=
  hyp_mono x y b ((degree_eq _ _).mp e).1 p

theorem hierarchy_inv (h : Well o) (a : TLe o x) (e : degree x = degree y) :
    degree (hierarchy o x) = degree (hierarchy o y) := by
  obtain ⟨l,r⟩ := (degree_eq _ _).mp e
  exact (degree_eq _ _).mpr ⟨hierarchy_mono h l (a.trans l),hierarchy_mono h r a⟩

/-- Plug this predicate in place of H in the shared reduction. -/
def Upper (o x b : Real M) :=
  TLe o x ∧ TLe b (hierarchy o x) ∧ TLe (jump (jump b)) (hierarchy o x)

theorem upperD (o : Real M) : PairD M (Upper o) := by
  intro Γ A X Y x b
  let a := hierarchyD (RV.const o) x
  exact (D.TLe (RV.const o) x).and
    ((D.TLe b a).and (D.TLe (jumpD (jumpD b)) a))

theorem upper_inv (h : Well o) (x y b : Real M) (e : degree x = degree y)
    (p : Upper o x b) : Upper o y b :=
  let a := ((degree_eq _ _).mp e).1
  let l := hierarchy_mono h a (p.1.trans a)
  ⟨p.1.trans a,p.2.1.trans l,p.2.2.trans l⟩

theorem upper_hyp (h : Well o) (p : Upper o x b) : HYP x b :=
  ⟨o,p.1,h,p.2.1⟩

/-- The input and output unfold to the shared BoundedAt predicate.
No new definition of LR or of a degree map is required. -/
theorem fixed_lr (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    (c : Cof (fun x => ∃ A B, F x = degree A ∧ HYP x B ∧
      ∀ z, MartinLof B z → MartinLof A z)) :
    ∃ K : Real M, Full K ∧ OnCone (fun x => ∃ A B, F x = degree A ∧ Upper K x B ∧
      ∀ z, MartinLof B z → MartinLof A z) := by
  let P := fun x B => ∃ A, F x = degree A ∧ ∀ z, MartinLof B z → MartinLof A z
  have d : PairD M P := by
    intro Γ C X Y x y
    apply D.exR
    let a := RV.view (IU823FO.V.last C)
    apply D.and ((f.1.graph x.up).eq (V.degree a))
    apply D.allR
    let z := RV.view (IU823FO.V.last C.up)
    exact (mlD y.up.up z).imp (mlD a.up z)
  have inv : ∀ x y, degree x = degree y → ∀ b, P x b → P y b := by
    rintro x y e b ⟨A,u,p⟩
    exact ⟨A,(f.2.2 _ _ e).symm.trans u,p⟩
  have q : Cof (fun x => ∃ b, P x b ∧ HYP x b) := by
    intro v
    obtain ⟨x,l,A,B,e,t,p⟩ := c v
    exact ⟨x,l,B,⟨A,e,p⟩,t⟩
  obtain ⟨K,h,v,m⟩ := fixed_cone (P:=P) ad d inv q
  refine ⟨K,h,v,fun x l => ?_⟩
  obtain ⟨u,B,⟨A,e,r⟩,t⟩ := m x l
  exact ⟨A,B,e,⟨u,t⟩,r⟩

end MartinLR.Hyp
