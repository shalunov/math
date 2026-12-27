import IU13BLBranches

/-! Comparison of an IF input against a target with two existential-
universal definitions. A fixed digit chooses the case before the
universal Baire quantifier. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {F d P W I A D R S x y a b e u v i j Q H f z k T C : M.obj}
variable {U V : M.obj → M.obj → M.obj → M.obj → Prop}

def Defines (M : ZFCModel.{u}) (A : M.obj) (U : M.obj → M.obj → M.obj → M.obj → Prop) :=
  ∀ a b, real M a → real M b → (M.atPair A a b ↔
    ∃ p, M.Map p M.omega M.omega ∧ ∀ q, M.Map q M.omega M.omega → U a b p q)

def Match (M : ZFCModel.{u}) (F d x a b : M.obj)
    (U V : M.obj → M.obj → M.obj → M.obj → Prop) :=
  ∃ i p z, M.mem i M.omega ∧ M.Map p M.omega M.omega ∧ M.Map z M.omega M.omega ∧
    ∀ q, M.Map q M.omega M.omega →
      ((i = M.empty ∧ pathCheck M F d x z ∧ U a b p q) ∨
       (i ≠ M.empty ∧ ¬pathCheck M F d x q ∧ V a b p q))

theorem match_iff (w : words M F) (m : M.Map d F M.omega) (s : WF M F d W)
    (c : complement M (M.power M.omega) W I)
    (r : Defines M A U) (t : Defines M D V) (hx : real M x)
    (ha : real M a) (hb : real M b) (neg : M.atPair D a b ↔ ¬M.atPair A a b) :
    Match M F d x a b U V ↔ (M.mem x I ↔ M.atPair A a b) := by
  have l := source_iff w m s c hx
  constructor
  · rintro ⟨i,p,z,_,hp,hz,j⟩
    by_cases e : i = M.empty
    · have h (q) (hq : M.Map q M.omega M.omega) :=
        ((j q hq).resolve_right (fun a => a.1 e)).2
      exact ⟨fun _ => (r a b ha hb).mpr ⟨p,hp,fun _ v => (h _ v).2⟩,
        fun _ => l.mpr ⟨z,hz,(h z hz).1⟩⟩
    · have h (q) (hq : M.Map q M.omega M.omega) :=
        ((j q hq).resolve_left (fun a => e a.1)).2
      have no := neg.mp ((t a b ha hb).mpr ⟨p,hp,fun _ v => (h _ v).2⟩)
      refine ⟨fun u => ?_,fun j => (no j).elim⟩
      obtain ⟨q,v,y⟩ := l.mp u
      exact ((h q v).1 y).elim
  · intro e
    by_cases k : M.mem x I
    · obtain ⟨z,hz,j⟩ := l.mp k
      obtain ⟨p,hp,u⟩ := (r a b ha hb).mp (e.mp k)
      exact ⟨_,p,z,M.laws.infinity.1.1,hp,hz,fun _ hq => .inl ⟨rfl,j,u _ hq⟩⟩
    obtain ⟨p,hp,u⟩ := (t a b ha hb).mp (neg.mpr (fun g => k (e.mpr g)))
    exact ⟨_,p,p,M.laws.infinity.1.2 _ M.laws.infinity.1.1,hp,hp,
      fun q hq => .inr ⟨M.succ_ne _,fun j => k (l.mpr ⟨q,hq,j⟩),u _ hq⟩⟩

end IU13B.ModelBT.Wadge.Projective
