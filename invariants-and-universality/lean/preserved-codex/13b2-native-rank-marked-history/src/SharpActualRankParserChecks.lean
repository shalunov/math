import SharpActualRankMapStocks
import SharpLiteralDefUnique

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "D" => M.app H κ

theorem sharp_actual_rank_member (X : (V).obj) {x : M.obj} (hx : M.mem x X.val) :
    M.mem x D := v.trans h.1.1 (at_top _ _) _ X.property _ hx

include h v in
theorem sharp_actual_rank_ordered_components {x y : M.obj}
    (r : M.mem (M.ordered x y) D) : M.mem x D ∧ M.mem y D := by
  have trans := v.trans h.1.1 (at_top _ _)
  have p : M.mem (M.pair x y) (M.ordered x y) :=
    (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  have q := trans _ r _ p
  exact ⟨trans _ q _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    trans _ q _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

/-- Literal same tagged table, including its actual nonstandard source
slots, has the same raw row reads in the actual Vκ and ambient models. -/
theorem sharp_actual_rank_tag_read (e t i j : (V).obj) :
    sharpTagAt V e t i j ↔ sharpTagAt M e.val t.val i.val j.val := by
  constructor
  · rintro ⟨a,p,q⟩
    exact ⟨a.val,p,q⟩
  · rintro ⟨a,p,q⟩
    let a' : (V).obj := ⟨a,(sharp_actual_rank_ordered_components h v (sharp_actual_rank_member h v e p)).2⟩
    exact ⟨a',p,q⟩

private theorem rank_tag_indices (e : (V).obj) {t i j : M.obj}
    (p : sharpTagAt M e.val t i j) : M.mem i D ∧ M.mem j D := by
  obtain ⟨a,pa,qa⟩ := p
  let a' : (V).obj := ⟨a,(sharp_actual_rank_ordered_components h v (sharp_actual_rank_member h v e pa)).2⟩
  exact sharp_actual_rank_ordered_components h v (sharp_actual_rank_member h v a' qa)

/-- Whole rank decrease is genuinely absolute for this parser tuple,
since every ambient participant in any displayed edge already belongs
to this same rank model. No external Nat bound on indices is used. -/
theorem sharp_actual_rank_parser_decrease (Child e k : (V).obj) :
    sharpParserRanks V Child e k ↔ sharpParserRanks M Child.val e.val k.val := by
  constructor
  · intro down t i j n m ht ij ni mj
    let t' : (V).obj := ⟨t,sharp_actual_rank_member h v Child ht⟩
    have ij' := rank_tag_indices h v e ij
    let i' : (V).obj := ⟨i,ij'.1⟩
    let j' : (V).obj := ⟨j,ij'.2⟩
    let n' : (V).obj := ⟨n,(sharp_actual_rank_ordered_components h v (sharp_actual_rank_member h v k ni)).2⟩
    let m' : (V).obj := ⟨m,(sharp_actual_rank_ordered_components h v (sharp_actual_rank_member h v k mj)).2⟩
    exact down t' i' j' n' m' ht ((sharp_actual_rank_tag_read h v e t' i' j').mpr ij) ni mj
  · intro down t i j n m ht ij ni mj
    exact down t.val i.val j.val n.val m.val ht
      ((sharp_actual_rank_tag_read h v e t i j).mp ij) ni mj

/-- The complete six-profile syntax test is absolute for actual rank
objects, not only for separately supplied standard finite formula roots. -/
theorem sharp_actual_rank_code_grammar (Tags Masks e : (V).obj) :
    sharpCodeGrammar V Tags Masks e ↔ sharpCodeGrammar M Tags.val Masks.val e.val := by
  constructor
  · intro w
    constructor
    · intro t i j k ht hij hik
      let t' : (V).obj := ⟨t,sharp_actual_rank_member h v Tags ht⟩
      have ij := rank_tag_indices h v e hij
      let i' : (V).obj := ⟨i,ij.1⟩
      let j' : (V).obj := ⟨j,ij.2⟩
      let k' : (V).obj := ⟨k,(rank_tag_indices h v e hik).2⟩
      exact congrArg Subtype.val (w.1 t' i' j' k' ht
        ((sharp_actual_rank_tag_read h v e t' i' j').mpr hij)
        ((sharp_actual_rank_tag_read h v e t' i' k').mpr hik))
    · intro i hi
      let i' : (V).obj := ⟨i,sharp_actual_rank_member h v (V).omega hi⟩
      obtain ⟨m,hm,read⟩ := w.2 i' hi
      refine ⟨m.val,hm,fun t ht => ?_⟩
      let t' : (V).obj := ⟨t,sharp_actual_rank_member h v Tags ht⟩
      constructor
      · rintro ⟨j,p⟩
        let j' : (V).obj := ⟨j,(rank_tag_indices h v e p).2⟩
        exact (read t' ht).mp ⟨j',(sharp_actual_rank_tag_read h v e t' i' j').mpr p⟩
      · intro tm
        obtain ⟨j,p⟩ := (read t' ht).mpr tm
        exact ⟨j.val,(sharp_actual_rank_tag_read h v e t' i' j).mp p⟩
  · intro w
    constructor
    · intro t i j k ht hij hik
      exact Subtype.ext (w.1 t.val i.val j.val k.val ht
        ((sharp_actual_rank_tag_read h v e t i j).mp hij)
        ((sharp_actual_rank_tag_read h v e t i k).mp hik))
    · intro i hi
      obtain ⟨m,hm,read⟩ := w.2 i.val hi
      let m' : (V).obj := ⟨m,sharp_actual_rank_member h v Masks hm⟩
      refine ⟨m',hm,fun t ht => ?_⟩
      constructor
      · rintro ⟨j,p⟩
        exact (read t.val ht).mp ⟨j.val,(sharp_actual_rank_tag_read h v e t i j).mp p⟩
      · intro tm
        obtain ⟨j,p⟩ := (read t.val ht).mpr tm
        let j' : (V).obj := ⟨j,(rank_tag_indices h v e p).2⟩
        exact ⟨j',(sharp_actual_rank_tag_read h v e t i j').mpr p⟩

end IU13B2.Dyadic.InternalTree.Loom
