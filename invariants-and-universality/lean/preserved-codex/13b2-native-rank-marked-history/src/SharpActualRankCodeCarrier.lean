import SharpActualRankParserChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v

/-- All actual ambient pairs from two rank objects occur in the
same rank-model cartesian product, not merely external finite pairs. -/
theorem sharp_actual_rank_product (X Y P : (V).obj) :
    (V).Product X Y P ↔ M.Product X.val Y.val P.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro hp p
    constructor
    · intro q
      let p' : (V).obj := ⟨p,tr _ P.property _ q⟩
      obtain ⟨a,b,ha,hb,e⟩ := (hp p').mp q
      exact ⟨a.val,b.val,ha,hb,congrArg Subtype.val e⟩
    · rintro ⟨a,b,ha,hb,rfl⟩
      let a' : (V).obj := ⟨a,tr _ X.property _ ha⟩
      let b' : (V).obj := ⟨b,tr _ Y.property _ hb⟩
      exact (hp ((V).ordered a' b')).mpr ⟨a',b',ha,hb,rfl⟩
  · intro hp p
    constructor
    · intro q
      obtain ⟨a,b,ha,hb,e⟩ := (hp p.val).mp q
      let a' : (V).obj := ⟨a,tr _ X.property _ ha⟩
      let b' : (V).obj := ⟨b,tr _ Y.property _ hb⟩
      exact ⟨a',b',ha,hb,Subtype.ext e⟩
    · rintro ⟨a,b,ha,hb,rfl⟩
      exact (hp _).mpr ⟨a.val,b.val,ha,hb,rfl⟩

/-- The *entire* intrinsic grammar-valid code stock of the rank
interpretation, including all nonstandard original internal roots,
has the same ambient membership specification. -/
theorem sharp_actual_rank_literal_code_stock
    (P C : (V).obj)
    (code : ∀ c : (V).obj, (V).mem c C ↔ ∃ e k i,
      (V).Map e (V).omega ((V).power P) ∧ (V).Map k (V).omega (V).omega ∧
      (V).mem i (V).omega ∧ c = (V).ordered ((V).ordered e k) i ∧
      sharpParserRanks V (sharpChildrenTags V) e k ∧
      sharpCodeGrammar V (V).omega (sharpLiteralMasks V) e) :
    ∀ c, M.mem c C.val ↔ ∃ e k i,
      M.Map e M.omega (M.power P.val) ∧ M.Map k M.omega M.omega ∧
      M.mem i M.omega ∧ c = M.ordered (M.ordered e k) i ∧
      sharpParserRanks M (sharpChildrenTags M) e k ∧
      sharpCodeGrammar M M.omega (sharpLiteralMasks M) e := by
  have tr := v.trans h.1.1 (at_top _ _)
  have ch : (sharpChildrenTags V).val = sharpChildrenTags M := rfl
  have ms : (sharpLiteralMasks V).val = sharpLiteralMasks M := rfl
  intro c
  constructor
  · intro hc
    let c' : (V).obj := ⟨c,tr _ C.property _ hc⟩
    obtain ⟨e,k,i,me,mk,hi,eq,down,gram⟩ := (code c').mp hc
    exact ⟨e.val,k.val,i.val,(RankSets.map_iff h v e _ _).mp me,
      (RankSets.map_iff h v k _ _).mp mk,hi,congrArg Subtype.val eq,
      ch ▸ (sharp_actual_rank_parser_decrease h v (sharpChildrenTags V) e k).mp down,
      ms ▸ (sharp_actual_rank_code_grammar h v (V).omega (sharpLiteralMasks V) e).mp gram⟩
  · rintro ⟨e,k,i,me,mk,hi,rfl,down,gram⟩
    let w := (V).omega
    let E := (V).power P
    let e' : (V).obj := ⟨e,rank_map_mem h v w.property E.property me⟩
    let k' : (V).obj := ⟨k,rank_map_mem h v w.property w.property mk⟩
    let i' : (V).obj := ⟨i,tr _ w.property _ hi⟩
    exact (code ((V).ordered ((V).ordered e' k') i')).mpr
      ⟨e',k',i',(RankSets.map_iff h v e' w E).mpr me,
        (RankSets.map_iff h v k' w w).mpr mk,hi,rfl,
        (sharp_actual_rank_parser_decrease h v (sharpChildrenTags V) e' k').mpr (ch.symm ▸ down),
        (sharp_actual_rank_code_grammar h v (V).omega (sharpLiteralMasks V) e').mpr (ms.symm ▸ gram)⟩

end IU13B2.Dyadic.InternalTree.Loom
