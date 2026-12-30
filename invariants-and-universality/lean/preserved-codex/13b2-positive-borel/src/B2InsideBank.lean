import B2InsideConstants
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

variable {A D c E n R₀ : V.obj} {N : SharpTruthFrame V U A}

variable {L : Lexicon V}

def Lexicon.pack (L : Lexicon V) (A : V.obj) :=
  V.ordered L.K (sharpPackMarked V L.C L.el L.er L.ml L.mr L.markTag L.l L.r L.b A)

structure bankGiven (V : ZFCModel.{0}) (I : V.obj → Prop) (p : V.obj) (L : Lexicon V)
    (A : V.obj) : Prop where
  om : givenField V I p V.omega
  zero : givenField V I p V.empty
  codes : givenField V I p L.C
  el : givenField V I p L.el
  er : givenField V I p L.er
  ml : givenField V I p L.ml
  mr : givenField V I p L.mr
  marker : givenField V I p L.markTag
  left : givenField V I p L.l
  right : givenField V I p L.r
  body : givenField V I p L.b
  par : givenField V I p A
  rank : givenField V I p L.K

theorem unpack_bank (h : SharpActualInnerZF V I) (ip : I (L.pack A)) :
    bankGiven V I (L.pack A) L A := by
  obtain ⟨rank,a₀⟩ := givenField.parts h (field_root ip)
  obtain ⟨om,a₁⟩ := givenField.parts h a₀
  obtain ⟨zero,a₂⟩ := givenField.parts h a₁
  obtain ⟨codes,a₃⟩ := givenField.parts h a₂
  obtain ⟨el,a₄⟩ := givenField.parts h a₃
  obtain ⟨er,a₅⟩ := givenField.parts h a₄
  obtain ⟨ml,a₆⟩ := givenField.parts h a₅
  obtain ⟨mr,a₇⟩ := givenField.parts h a₆
  obtain ⟨marker,a₈⟩ := givenField.parts h a₇
  obtain ⟨left,a₉⟩ := givenField.parts h a₈
  obtain ⟨right,a₁₀⟩ := givenField.parts h a₉
  obtain ⟨body,par⟩ := givenField.parts h a₁₀
  exact ⟨om,zero,codes,el,er,ml,mr,marker,left,right,body,par,rank⟩

theorem insideDef.isMap (h : SharpActualInnerZF V I) (p : V.obj) (f x y : Nat) :
    insideDef V I p (fun s => V.Map (s f) (s x) (s y)) := by
  have d : insideDef V I p (fun s =>
      (∀ t, V.mem t (s f) → ∃ i, V.mem i (s x) ∧ ∃ z, V.mem z (s y) ∧ t = V.ordered i z) ∧
      ∀ i, V.mem i (s x) → ∃ z, V.mem z (s y) ∧ V.atPair (s f) i z ∧
        ∀ w, I w → V.atPair (s f) i w → w = z) := by
    repeat first | apply insideDef.both | apply insideDef.allMem h | apply insideDef.someMem h | apply insideDef.forall | apply insideDef.imp | apply insideDef.pair h | apply insideDef.ordered h | apply insideDef.eq
  refine d.congr ?_
  intro s m
  constructor
  · rintro ⟨t,u⟩
    have eq (i) (b : V.mem i (s x)) (z) (v : V.atPair (s f) i z) : V.app (s f) i = z := by
      obtain ⟨w,_,iw,unique⟩ := u _ b
      exact (V.laws.application _ _ _ iw (fun _ l => unique _ (h.right (m _) l) l)).trans
        (unique _ (h.right (m _) v) v).symm
    constructor
    · intro k a
      obtain ⟨i,b,z,_,rfl⟩ := t k a
      exact ⟨i,b,by rw [eq _ b _ a]⟩
    intro i b
    obtain ⟨z,r,v,_⟩ := u _ b
    rw [eq _ b _ v]
    exact ⟨r,v⟩
  intro t
  refine ⟨?_,fun _ a => ⟨_,(t.2 _ a).1,(t.2 _ a).2,fun _ _ e => (map_at t e).symm⟩⟩
  intro i b
  obtain ⟨j,a,e⟩ := t.1 _ b
  exact ⟨_,a,_,(t.2 _ a).1,e⟩

end IU13B2.Dyadic.InternalTree.Loom
