import IU633Reals
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {G : M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def Class (r : Real M) (q : M.obj) := ∀ t, M.mem t q ↔ ∃ s, t = code s ∧ E0 r s
def cls (r : Real M) := pick M.empty (Class r)

theorem classDef {x : Γ → Real M} {q : Γ → M.obj} (d : RV A x) (u : V A q) :
    D A (fun a => Class (x a) (q a)) := by
  unfold Class
  apply D.all; apply D.iff
  · exact (V.last _).mem u.up
  apply D.exR; apply D.and
  · exact (V.last _).up.eq (codeDef (RV.view (V.last _)))
  · exact eDef d.up.up (RV.view (V.last _))

theorem clsDef {x : Γ → Real M} (d : RV A x) : V A (fun a => cls (x a)) :=
  V.pick (r:=fun a => Class (x a)) (V.const _) (classDef d.up (V.last _))

theorem classUnique {r : Real M} {q q' : M.obj} (h : Class r q) (k : Class r q') : q = q' :=
  M.ext _ _ fun t => (h t).trans (k t).symm

theorem class_spec (r : Real M) : Class r (cls r) := by
  obtain ⟨C,h⟩ := rangeR (M:=M) (f:=code) (codeDef (RV.view (V.root _)))
  obtain ⟨q,hq⟩ := sep (M:=M) C (p:=fun t => ∃ s, t = code s ∧ E0 r s) (by
    apply D.exR; apply D.and
    · exact (V.root _).up.eq (codeDef (RV.view (V.last _)))
    · exact eDef (RV.const _) (RV.view (V.last _)))
  have e : Class r q := fun t => (hq t).trans ⟨And.right, fun u =>
    ⟨(h t).mpr (by obtain ⟨s,hs,_⟩ := u; exact ⟨s,hs⟩),u⟩⟩
  rwa [cls,pick_spec e (fun _ k => classUnique k e)]

theorem cls_eq (r s : Real M) : cls r = cls s ↔ E0 r s := by
  constructor
  · intro e
    have hs := (class_spec s _).mpr ⟨s,rfl,eRefl s⟩
    rw [← e] at hs
    obtain ⟨u,h,k⟩ := (class_spec r _).mp hs
    rwa [code_inj h]
  · intro e
    apply M.ext
    intro t
    rw [class_spec r, class_spec s]
    exact ⟨fun ⟨u,h,k⟩ => ⟨u,h,eTrans (eSymm e) k⟩,fun ⟨u,h,k⟩ => ⟨u,h,eTrans e k⟩⟩

def QuotSet (M : Model.{u}) (Q : M.obj) := ∀ q, M.mem q Q ↔ ∃ x, q = cls (M:=M) x
theorem quotient_iff (Q : M.obj) :
    (model M).quotient M.omega M.empty (1 : N M).v Q ↔ QuotSet M Q := by
  have core (x : Real M) (y : M.obj) :
      ((model M).fn y M.omega (two M) ∧ ∃ n, M.mem n M.omega ∧ ∀ i,
        M.mem i M.omega → ¬ M.mem i n → ∀ b,
          M.mem (M.ordered i b) (code x) ↔ M.mem (M.ordered i b) y) ↔
      ∃ s, y = code s ∧ E0 x s := by
    constructor
    · rintro ⟨f,h⟩
      obtain ⟨s,rfl⟩ := fn_code f
      exact ⟨s,rfl,(tail_iff x s).mp h⟩
    · rintro ⟨s,rfl,h⟩
      exact ⟨code_fn s,(tail_iff x s).mpr h⟩
  constructor
  · intro h q
    refine (h q).trans ⟨?_,?_⟩
    · rintro ⟨f,hf,u⟩
      obtain ⟨r,rfl⟩ := fn_code (M:=M) hf
      exact ⟨r,classUnique (fun y => (u y).trans (core r y)) (class_spec r)⟩
    · rintro ⟨r,rfl⟩
      exact ⟨_,code_fn r,fun y => (class_spec r y).trans (core r y).symm⟩
  · intro h q
    refine (h q).trans ⟨?_,?_⟩
    · rintro ⟨r,rfl⟩
      exact ⟨_,code_fn r,fun y => (class_spec r y).trans (core r y).symm⟩
    · rintro ⟨f,hf,u⟩
      obtain ⟨r,rfl⟩ := fn_code (M:=M) hf
      exact ⟨r,classUnique (fun y => (u y).trans (core r y)) (class_spec r)⟩

theorem quotient_exists (M : Model.{u}) :
    ∃ Q, (model M).quotient M.omega M.empty (1 : N M).v Q := by
  obtain ⟨Q,h⟩ := rangeR (M:=M) (f:=cls) (clsDef (RV.view (V.root _)))
  exact ⟨Q,(quotient_iff (M:=M) _).mpr h⟩

theorem sendDef {x : Γ → Real M} (G : M.obj) (d : RV A x) :
    RV A (fun a => send G (x a)) := (outDef G d).tape

theorem one_row (d : DenseCode M G) {Q : M.obj}
    (hq : (model M).quotient M.omega M.empty (1 : N M).v Q) :
    ∃ S g, (model M).full Q S ∧ (model M).emb g Q S ∧
      (∀ t, M.mem t g ↔ ∃ x : Real M, t = M.ordered (cls x) (cls (send G x))) ∧
      (∀ q, M.mem q S ↔ ∃ x : Real M, q = cls (send G x)) ∧
      ∀ q, M.mem q S → ∃ x, passes G x ∧ q = cls (M:=M) x := by
  have h := (quotient_iff (M:=M) _).mp hq
  obtain ⟨T,hT⟩ := rangeR (M:=M) (f:=fun x => cls (send G x))
    (clsDef (sendDef G (RV.view (V.root _))))
  obtain ⟨g,hg⟩ := rangeR (M:=M) (f:=fun x => M.ordered (cls x) (cls (send G x)))
    ((clsDef (RV.view (V.root _))).ord (clsDef (sendDef G (RV.view (V.root _)))))
  have rel {a b} (e : M.mem (M.ordered a b) g) :
      ∃ x : Real M, a = cls x ∧ b = cls (send G x) := by
    obtain ⟨x,ex⟩ := (hg _).mp e
    exact ⟨x,op_inj (M:=M) ex⟩
  have emb : (model M).emb g Q T := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro t ht
      obtain ⟨x,rfl⟩ := (hg _).mp ht
      exact (cart_spec (M:=M) _ _ _).mpr
        ⟨_,_,rfl,(h _).mpr ⟨x,rfl⟩,(hT _).mpr ⟨x,rfl⟩⟩
    · intro a b c hb hc
      obtain ⟨x,rfl,rfl⟩ := rel hb
      obtain ⟨y,e,rfl⟩ := rel hc
      exact (cls_eq _ _).mpr ((reduction d x y).mpr ((cls_eq _ _).mp e))
    · intro q hq'
      obtain ⟨x,rfl⟩ := (h _).mp hq'
      exact ⟨_,(hT _).mpr ⟨x,rfl⟩,(hg _).mpr ⟨x,rfl⟩⟩
    · intro a b c ha hb
      obtain ⟨x,rfl,rfl⟩ := rel ha
      obtain ⟨y,rfl,e⟩ := rel hb
      exact (cls_eq _ _).mpr ((reduction d x y).mp ((cls_eq _ _).mp e))
  refine ⟨T,g,⟨?_,g,emb,?_⟩,emb,hg,hT,?_⟩
  · intro q hq'
    obtain ⟨x,rfl⟩ := (hT _).mp hq'
    exact (h _).mpr ⟨_,rfl⟩
  · intro q hq'
    obtain ⟨x,rfl⟩ := (hT _).mp hq'
    exact ⟨_,(h _).mpr ⟨x,rfl⟩,(hg _).mpr ⟨x,rfl⟩⟩
  · intro q hq'
    obtain ⟨x,rfl⟩ := (hT _).mp hq'
    exact ⟨_,pass d x,rfl⟩

end IU633FO
