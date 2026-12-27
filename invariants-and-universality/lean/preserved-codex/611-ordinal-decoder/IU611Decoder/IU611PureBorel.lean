import IU611PureOrdinal

/-! A pure membership formula for decoding the ordinal parameter. The label graph guard justifies using the existing evaluation clause. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} [z : ZF M]
variable {E : Frame M α}

theorem Pure.archive {u a : α → M.obj} (hu : Var E u) (ha : Var E a) :
    Pure E (fun x => Archive M (u x) (a x)) := by
  unfold Archive Ordinals
  repeat' first | apply Pure.interpret | pureStep

theorem Pure.treeParameter {u d t l f n : α → M.obj}
    (hu : Var E u) (hd : Var E d) (ht : Var E t) (hl : Var E l) (hf : Var E f) (hn : Var E n) :
    Pure E (fun x => TreeParameter M (u x) (d x) (t x) (l x) (f x) (n x)) := by
  unfold TreeParameter
  repeat' first | apply Pure.archive | apply Pure.tag | pureStep

def AcceptFormula (M : Sets.{u}) (u x : M.obj) :=
  ∃ d t l f n v, M.Ordinal d ∧ TreeParameter M u d t l f n ∧ GraphOn M f l ∧
    (F.evaluationClause.holds M.mem (push v (push x (F.treeEnv M M.empty d t l f n)))) ∧
      M.mem M.empty v

omit z in
theorem Pure.evalClause {d t l f n x v : α → M.obj}
    (hd : Var E d) (ht : Var E t) (hl : Var E l) (hf : Var E f) (hn : Var E n)
    (hx : Var E x) (hv : Var E v) :
    Pure E (fun i => F.evaluationClause.holds M.mem
      (push (v i) (push (x i) (F.treeEnv M M.empty (d i) (t i) (l i) (f i) (n i))))) := by
  apply Pure.applied
  rintro (_|_|_|_|_|_|_|_|_|_|_|i) <;> simp only [F.treeEnv,F.params,env,push] <;> pureStep

theorem Pure.accept {u x : α → M.obj} (hu : Var E u) (hx : Var E x) :
    Pure E (fun i => AcceptFormula M (u i) (x i)) := by
  unfold AcceptFormula
  repeat' first | apply Pure.treeParameter | apply Pure.evalClause | apply Pure.graph | pureStep

variable {d t l f n x u a c r : M.obj}

theorem CodeFor.formula (h : CodeFor M a d t l f n) (k : TreeParameter M u d t l f n)
    (hx : Baire M x) : AcceptFormula M u x ↔ M.mem x a := by
  constructor
  · rintro ⟨_,_,_,_,_,_,o,g,p,w,v⟩
    exact (h.decoded k hx).mp ⟨_,_,_,_,_,_,o,g,(F.evaluationH p).mp w,v⟩
  intro m
  obtain ⟨v,hv,e⟩ := h.2 x hx
  have p := h.1.2.2.2.2.2.2.2.1
  exact ⟨_,_,_,_,_,_,h.1.1,k,p,(F.evaluationH p).mpr hv,e.mpr m⟩

theorem realSetOD (ad : ADPlus M) (h : ∀ x, M.mem x a → Baire M x) :
    ∃ u, Ordinals M u ∧ RelativeOD M u u a := by
  obtain ⟨d,t,l,f,n,k⟩ := ad.borel a h
  obtain ⟨u,ou,tag⟩ := treeParameterExists k.1
  have k' : CodeFor M a d t l f n := k
  let P := fun y => ∀ w, M.mem w y ↔ Baire M w ∧ AcceptFormula M u w
  have du : Var (Frame.fixed M u) (fun _ => u) := ⟨1,fun _ => rfl⟩
  have dy : Var (Frame.fixed M u) id := ⟨0,fun _ => rfl⟩
  have defn : Pure (Frame.fixed M u) P := by
    unfold P Baire
    repeat' first | apply Pure.accept | pureStep
  refine ⟨_,ou,reflectOD (u:=u) defn (fun y => ?_)⟩
  have eq (w) : M.mem w a ↔ Baire M w ∧ AcceptFormula M u w :=
    ⟨fun l => ⟨h _ l,(k'.formula tag (h _ l)).mpr l⟩,fun l => (k'.formula tag l.1).mp l.2⟩
  exact ⟨fun p => z.ext _ _ (fun w => (p w).trans (eq w).symm),fun e => e.symm ▸ eq⟩

end IU611.L
