import B2MoveVertex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def ordMove (V : ZFCModel.{0}) (B α β : V.obj) (R : V.obj → V.obj → Prop) :=
  MarkAgreement V B R ∧ R B B ∧ R α α ∧ R β β ∧ (∀ i, V.mem i α → R i i)

theorem inTransFields (h : V.isTrans T) (q : V.mem (V.ordered a b) T) :
    V.mem a T ∧ V.mem b T := by
  have w := h _ q _ ((V.laws.pair_spec (V.singleton a) (V.pair a b) _).mpr (.inr rfl))
  exact ⟨h _ w _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    h _ w _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

def markedPacket (M : Presentation O) (α X Y β f B T k τ ρ ξ : V.obj) :=
  Marked V α X Y β f B T k (sharpForcingPacket M τ ρ ξ)

theorem markedPacket.fields (h : markedPacket M α X Y β f B T k τ ρ ξ) :
    V.mem M.carrier T ∧ V.mem M.edges T ∧ V.mem τ T ∧ V.mem ρ T ∧ V.mem ξ T := by
  have p := inTransFields h.trans h.root
  have a := inTransFields h.trans p.1
  have b := inTransFields h.trans p.2
  have c := inTransFields h.trans b.1
  exact ⟨a.1,a.2,c.1,c.2,b.2⟩

def movesValue (M : Presentation O) (g : Generic O S) (T : V.obj)
    (R : V.obj → V.obj → Prop) (x y : (extension M g).obj) :=
  (∃ i j, V.Ordinal i ∧ V.Ordinal j ∧ R i j ∧ check M g i = x ∧ check M g j = y) ∨
    ∃ i, V.mem i T ∧ g.name i = x ∧ g.name i = y

variable {R : V.obj → V.obj → Prop}

theorem markedPacket.entry (h : markedPacket M α X Y β f B T k τ ρ ξ)
    (o : ordMove V B α β R) {x y : (extension M g).obj}
    (a : movesValue M g T R x y) :
    ∃ i j c, sharpLiteralConstructible V B i ∧ sharpLiteralConstructible V B j ∧
      markedStep V B R 6 i j ∧ evaluateSlot M g i c = x ∧ evaluateSlot M g j c = y := by
  obtain ⟨_,d,b,e,p⟩ := o
  rcases a with ⟨i,j,ic,jc,r,u,v⟩|⟨i,iT,u,v⟩
  · have l := sharp_literal_constructible_all_ordinals V B ic
    have w := sharp_literal_constructible_all_ordinals V B jc
    exact ⟨i,j,true,l,w,markedStep.grow (n := 0) r l w (Nat.zero_le _),u,v⟩
  have l := tape_parameter_fixed h b e d p iT
  exact ⟨i,i,false,l.1,l.1,l.2,u,v⟩

theorem markedPacket.lift (h : markedPacket M α X Y β f B T k τ ρ ξ)
    (o : ordMove V B α β R) (g : Generic O S)
    (s t : Nat → (extension M g).obj) (pairs : ∀ i, movesValue M g T R (s i) (t i)) (φ : Formula) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) s φ ↔
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) t φ := by
  choose r w c u v e i j using fun n => h.entry o (pairs n)
  have fix := fun x (a : V.mem x T) =>
    tape_parameter_fixed h o.2.2.1 o.2.2.2.1 o.2.1 o.2.2.2.2 a
  have p := fix _ h.fields.1
  have l := fix _ h.fields.2.1
  have q (y) (d : V.mem y M.carrier) :
      sharpSame V B (sharpForceFrame M y r) (sharpForceFrame M y w) := by
    apply o.1.step 6
    intro n
    rcases n with _|_|_|n
    · exact (fix _ (h.trans _ h.fields.1 _ d)).2
    · exact p.2
    · exact l.2
    exact e n
  have z := sharp_lift_names_and_checks M g p.1 l.1 u v q c φ
  rw [funext i,funext j] at z
  exact z

end IU13B2.Dyadic.InternalTree.Loom
