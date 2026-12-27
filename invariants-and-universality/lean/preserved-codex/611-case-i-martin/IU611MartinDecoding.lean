import IU611MartinAddresses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- Truth of the ordinal expression decoding relation descends by
induction on its own internally generated table of consequences. -/

variable {u : M.obj}

theorem addInner (ht : M.isTrans t) (x y : (model ht).obj) (h : L.Add M
    ((inc ht).up x) ((inc ht).up y) b) :
    (inc ht).up (adjoin (model ht) x y) = b := by
  haveI : ZF (model ht) := modelZF ht
  let j := inc ht
  apply z.ext
  intro i
  rw [j.members,h]
  constructor
  · rintro ⟨a,e,rfl⟩
    exact (adjoinH.mp e).imp j.mem.mpr (congrArg j.up)
  rintro (e|rfl)
  · obtain ⟨w,k,rfl⟩ := (j.members ..).mp e
    exact ⟨_,adjoinH.mpr (.inl k),rfl⟩
  exact ⟨_,adjoinH.mpr (.inr rfl),rfl⟩

theorem interpretDown (ht : M.isTrans t) (h : Interpret M i x) :
    RelUp (inc ht) (Interpret (model ht)) i x := by
  let N := model ht
  let w := inc ht
  haveI : ZF N := modelZF ht
  have d := transparentInc ht (Interpret N) (by apply D.binary;apply D.interpret <;> repeat' foStep)
  obtain ⟨a,_,cl⟩ := h
  obtain ⟨g,sub,hg⟩ := filterTable a d
  have st : Stable M a g := by
    intro b y p e
    refine (hg _ _).mpr ⟨p,?_⟩
    let B : M.Ordinal b → N.obj := fun o => ⟨_,innerOrdinal ht o⟩
    rcases e with ⟨o,k⟩|⟨j,m,l,q,r,k,v,hq,hr,add⟩
    · let Y : N.obj := ⟨_,innerOrdinal ht o⟩
      exact ⟨B k.ordinal,Y,rfl,rfl,interpretLeaf ((innerOrdinalIff ht Y).mp o)
        (encodeDown ht N.empty Y (B k.ordinal) k)⟩
    obtain ⟨J,Q,rfl,rfl,hQ⟩ := ((hg _ _).mp hq).2
    obtain ⟨K,R,rfl,rfl,hR⟩ := ((hg _ _).mp hr).2
    let L : N.obj := ⟨_,innerOrdinal ht v.ordinal⟩
    have t₁ := encodeDown ht N.one L (B k.ordinal) k
    have t₂ := encodeDown ht J K L v
    exact ⟨_,_,rfl,addInner ht Q R add,interpretAdd t₁ t₂ hQ hR
      (show IU611.L.Add N Q R (adjoin N Q R) from fun _ => adjoinH)⟩
  exact ((hg _ _).mp (cl _ sub st)).2

/-- Keep precisely the codes used for the archive. -/
def ExactArchive (M : Sets.{u}) (u a : M.obj) :=
  Archive M u a ∧ ∀ i, M.mem i u → ∃ x, Interpret M i x

theorem exactArchive (h : ∀ x, M.mem x a → Expressible M x) :
    ∃ u, ExactArchive M u a := by
  obtain ⟨v,hv⟩ := archiveExists h
  obtain ⟨u,k⟩ := separate v (P:=fun i => ∃ x, Interpret M i x)
    (by repeat' first | apply D.interpret | foStep)
  refine ⟨_,⟨fun _ m => hv.1 _ ((k _).mp m).1,fun x => ?_⟩,fun _ m => ((k _).mp m).2⟩
  rw [hv.2]
  exact ⟨fun ⟨_,l,q⟩ => ⟨_,(k _).mpr ⟨l,_,q⟩,q⟩,fun ⟨_,l,q⟩ => ⟨_,((k _).mp l).1,q⟩⟩

theorem archiveInside (ht : M.isTrans t) (hu : Inner M t u)
    (h : ExactArchive M u a) : Inner M t a := by
  let N := model ht
  haveI : ZF N := modelZF ht
  let j := inc ht
  let U : N.obj := ⟨_,hu⟩
  have sol (i) (hi : N.mem i U) : ∃ y, Interpret N i y ∧ Interpret M (j.up i) (j.up y) := by
    obtain ⟨_,m⟩ := h.2 _ (j.mem.mpr hi)
    obtain ⟨_,_,e,rfl,k⟩ := interpretDown ht m
    obtain rfl := j.injective e
    exact ⟨_,k,m⟩
  obtain ⟨A,q⟩ := replace U (R:=Interpret N) (by apply D.interpret <;> repeat' foStep)
    (fun i hi => by obtain ⟨_,e,_⟩ := sol _ hi;exact ⟨_,e,fun _ k => k.unique e⟩)
  have eq : j.up A = a := by
    apply z.ext
    intro x
    rw [h.1.2,j.members]
    constructor
    · rintro ⟨_,m,rfl⟩
      obtain ⟨_,l,v⟩ := (q _).mp m
      obtain ⟨_,e,w⟩ := sol _ l
      obtain rfl := v.unique e
      exact ⟨_,j.mem.mpr l,w⟩
    rintro ⟨i,hi,m⟩
    obtain ⟨_,l,rfl⟩ := (j.members _ U).mp hi
    obtain ⟨_,e,w⟩ := sol _ l
    exact ⟨_,(q _).mpr ⟨_,l,e⟩,w.unique m⟩
  exact eq ▸ (show Inner M t (j.up A) from A.property)

end IU611.Martin
