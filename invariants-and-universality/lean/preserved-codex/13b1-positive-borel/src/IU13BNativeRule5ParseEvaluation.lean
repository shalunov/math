import IU13BNativeRule5ParseEdges
import IU13BNativeRule5TarskiLower
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Scope
open _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}
  {U H P Raw Names m F Par Var Global S e k i g : V.obj}

/-- Unroll the three Tarski alternatives using actual parser indices. -/
def literalEval (V : ZFCModel.{0}) (H Par Var Global S e k i m g : V.obj) :=
  (∃ a b x y, edge V e (tag V 0) i a ∧ edge V e (tag V 1) i b ∧
    Read V Var m Global g a x ∧ Read V Var m Global g b y ∧ x = y) ∨
  (∃ a b x y, edge V e (tag V 2) i a ∧ edge V e (tag V 3) i b ∧
    Read V Var m Global g a x ∧ Read V Var m Global g b y ∧ V.mem x y) ∨
  (∃ a x, edge V e (tag V 4) i a ∧ Read V Var m Global g a x ∧ V.mem x Par) ∨
  (∃ b d, edge V e (tag V 5) i b ∧ edge V e (tag V 6) i d ∧
    (V.atPair S (Frame.packet V e k b m) g → V.atPair S (Frame.packet V e k d m) g)) ∨
  (∃ b, edge V e (tag V 7) i b ∧ ∀ x, V.mem x H →
    ∃ f, V.Map f V.omega H ∧ Shift V g f x ∧ V.atPair S (Frame.packet V e k b m) f)

theorem literal_eval_iff (sy : Syntax V P Raw) (tr : V.isTrans U) (ru : V.sub Raw U)
    (direct : DirectTarski V U H (tag V 2) (tag V 3) (tag V 4) (tag V 5) (tag V 6) (tag V 7)
      Par Var Global Raw Names S)
    (mn : V.mem m Names)
    (valid : ∀ a x, V.atPair m a x ∨ V.atPair Global a x → V.mem x H)
    (cr : V.mem (raw V e k i) Raw) (gm : V.Map g V.omega H) :
    V.atPair S (Frame.packet V e k i m) g ↔ literalEval V H Par Var Global S e k i m g := by
  have cu := ru _ cr
  have op (t a : V.obj) : OperandAt V U (raw V e k i) t a ↔ edge V e t i a :=
    (operand_at_iff tr cu _ _).trans root_operand_iff
  have ch (t d : V.obj) (dr : V.mem d Raw) :
      ChildAt V U (raw V e k i) t d ↔ ∃ b, d = raw V e k b ∧ edge V e t i b :=
    (child_at_iff tr cu (ru _ dr) _).trans root_child_iff
  have num {t a : V.obj} (rd : edge V e t i a) :=
    (edge_bounds sy.1 (decode_raw sy cr).1 rd).2.2
  have val {a x : V.obj} (r : Read V Var m Global g a x) : V.mem x H :=
    r.elim (fun ⟨_,_,ax⟩ => (pair_domain gm ax).2) (valid _ _)
  refine (direct _ _ _ cr mn gm).trans ?_
  constructor
  · rintro ((⟨a,_,b,_,x,_,y,_,l,r,v,w,h⟩|⟨a,_,b,_,x,_,y,_,l,r,v,w,h⟩|⟨a,_,x,_,o,v,h⟩)|
      ⟨b,br,d,dr,l,r,h⟩|⟨b,br,bd,h⟩)
    · exact .inl ⟨a,b,x,y,(op _ _).mp l,(op _ _).mp r,v,w,h⟩
    · exact .inr (.inl ⟨a,b,x,y,(op _ _).mp l,(op _ _).mp r,v,w,h⟩)
    · exact .inr (.inr (.inl ⟨a,x,(op _ _).mp o,v,h⟩))
    · obtain ⟨p,rfl,lp⟩ := (ch _ _ br).mp l
      obtain ⟨q,rfl,rq⟩ := (ch _ _ dr).mp r
      exact .inr (.inr (.inr (.inl ⟨p,q,lp,rq,h⟩)))
    · obtain ⟨p,rfl,ep⟩ := (ch _ _ br).mp bd
      exact .inr (.inr (.inr (.inr ⟨p,ep,h⟩)))
  · rintro (⟨a,b,x,y,l,r,v,w,h⟩|⟨a,b,x,y,l,r,v,w,h⟩|⟨a,x,o,v,h⟩|⟨b,d,l,r,h⟩|⟨b,bd,h⟩)
    · exact .inl (.inl ⟨_,num l,_,num r,_,val v,_,val w,(op _ _).mpr l,(op _ _).mpr r,v,w,h⟩)
    · exact .inl (.inr (.inl ⟨_,num l,_,num r,_,val v,_,val w,(op _ _).mpr l,(op _ _).mpr r,v,w,h⟩))
    · exact .inl (.inr (.inr ⟨_,num o,_,val v,(op _ _).mpr o,v,h⟩))
    · have br := raw_successor sy cr l
      have dr := raw_successor sy cr r
      exact .inr (.inl ⟨_,br,_,dr,(ch _ _ br).mpr ⟨_,rfl,l⟩,(ch _ _ dr).mpr ⟨_,rfl,r⟩,h⟩)
    · have br := raw_successor sy cr bd
      exact .inr (.inr ⟨_,br,(ch _ _ br).mpr ⟨_,rfl,bd⟩,h⟩)

/-- The upper compiler's row contract follows from ordinary Tarski
recursion and the free-variable graph on the same parser. -/
theorem rows_of_direct (sy : Syntax V P Raw) (ident : Identity V k)
    (tr : V.isTrans U) (ru : V.sub Raw U)
    (direct : DirectTarski V U H (tag V 2) (tag V 3) (tag V 4) (tag V 5) (tag V 6) (tag V 7)
      Par Var Global Raw Names S)
    (mn : V.mem m Names) (free : RawFree V Raw Var F)
    (valid : ∀ a x, V.atPair m a x ∨ V.atPair Global a x → V.mem x H) :
    Rows V P Raw k H S F m Var Global := by
  refine ⟨sy,ident,?_,?_,?_,?_⟩
  · intro e i cr row
    refine ⟨fun g gm h => ?_,slot_bot free cr row⟩
    have q := (literal_eval_iff sy tr ru direct mn valid cr gm).mp h
    unfold Row at row
    simp [literalEval,row] at q
  · intro e i a b eq cr row
    refine ⟨fun g gm => (literal_eval_iff sy tr ru direct mn valid cr gm).trans ?_,
      slot_atom free cr eq row⟩
    unfold Row at row
    cases eq <;> simp [literalEval,row,Bit,tag_eq]
  · intro e i a b cr row
    refine ⟨fun g gm => (literal_eval_iff sy tr ru direct mn valid cr gm).trans ?_,
      slot_imp free cr row⟩
    unfold Row at row
    simp [literalEval,row,Bit,tag_eq]
  · intro e i a cr row
    refine ⟨fun g gm => (literal_eval_iff sy tr ru direct mn valid cr gm).trans ?_,
      slot_all free cr row⟩
    unfold Row at row
    simp [literalEval,row,Bit,tag_eq]

end IU13B1.RankClock.Rule5.Scope
