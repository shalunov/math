import SharpActualEMEveryLength
import SharpActualEMSliceTruth

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {B U C E S p d g : V.obj}

/-- The only permitted mask containing a quantifier edge has that edge alone. -/
private theorem emQuantifierMask {m : V.obj} (hm : V.mem m (sharpLiteralMasks V))
    (body : V.mem (sharpTag V 7) m) : m = V.singleton (sharpTag V 7) := by
  have excl {a b : Nat} (ha : 7 ≠ a) (hb : 7 ≠ b)
      (h : V.mem (sharpTag V 7) (V.pair (sharpTag V a) (sharpTag V b))) : False :=
    ((V.laws.pair_spec _ _ _).mp h).elim
      (emCompiler_sharp_distinct_tags V ha) (emCompiler_sharp_distinct_tags V hb)
  unfold sharpLiteralMasks at hm
  obtain ⟨X,hX,hxm⟩ := (V.laws.union_spec _ _).mp hm
  obtain ⟨Y,hY,hyx⟩ := (V.laws.union_spec _ _).mp hX
  rcases (V.laws.pair_spec _ _ _).mp hY with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp hyx with rfl|rfl
    · rcases (V.laws.pair_spec _ _ _).mp hxm with rfl|rfl
      · exact (V.laws.empty_spec _ body).elim
      · exact (excl (a := 0) (b := 1) (by decide) (by decide) body).elim
    · rcases (V.laws.pair_spec _ _ _).mp hxm with rfl|rfl
      · exact (excl (a := 2) (b := 3) (by decide) (by decide) body).elim
      · exact (excl (a := 4) (b := 4) (by decide) (by decide) body).elim
  · have eq := ((V.laws.pair_spec _ _ _).mp hyx).elim id id
    subst X
    rcases (V.laws.pair_spec _ _ _).mp hxm with rfl|e
    · exact (excl (a := 5) (b := 6) (by decide) (by decide) body).elim
    · exact e

/-- At an arbitrary internal quantifier code the supplied body is unique.
The literal mask rules out both atomic and implication truth at this root. -/
theorem sharp_actual_em_quantifier_clause (G : SharpEMDecoder V)
    (frame : sharpEMTicketFrame V B U C E S) (pc : V.mem p G.C) (dc : V.mem d G.C)
    (pd : V.atPair G.Bdy p d) (gm : V.Map g V.omega U) :
    V.atPair S p g ↔ ∀ x, V.mem x U → sharpEMInst V U S d g x := by
  obtain ⟨_,_,_,_,_,reader⟩ := sharp_actual_em_slice_reader G frame
  rw [reader.step p g pc gm]
  obtain ⟨_,codes,el,_,ml,_,mark,fl,_,bdy⟩ := G.literal
  obtain ⟨e,k,i,_,_,iw,rfl,_,grammar⟩ := (codes _).mp pc
  obtain ⟨j,dj,rd⟩ := (emCompiler_sharp_literal_child_read V e k i _ d).mp
    ((bdy.2 _ _ pc dc).mp pd)
  have tag := emCompiler_sharp_tag_natural V 7
  obtain ⟨m,hm,slot⟩ := grammar.2 _ iw
  have mask := emQuantifierMask hm ((slot _ tag).mp ⟨j,rd⟩)
  have absent (t : Nat) (ne : t ≠ 7) {u : V.obj}
      (r : sharpTagAt V e (sharpTag V t) i u) : False := by
    have ht := (slot _ (emCompiler_sharp_tag_natural V t)).mp ⟨u,r⟩
    rw [mask] at ht
    exact emCompiler_sharp_distinct_tags V ne (((V.laws.pair_spec _ _ _).mp ht).elim id id)
  have noAtom (t : Nat) (ne : t ≠ 7) {R u : V.obj}
      (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V t)))
      (edge : V.atPair R (V.ordered (V.ordered e k) i) u) : False :=
    absent t ne ((emCompiler_sharp_literal_root_read V e k i _ u).mp
      ((rel.2 _ _ pc (emCompiler_sharp_rel_bound_cross rel edge).2).mp edge))
  constructor
  · rintro (atom|⟨q,_,qc,_,left,_,_⟩|⟨_,all⟩)
    · rcases atom with ⟨_,_,_,a,_,_,_⟩|⟨_,_,_,_,a,_,_,_,_⟩|⟨_,_,a,_,_⟩
      · exact (noAtom 0 (by decide) el a).elim
      · exact (noAtom 2 (by decide) ml a).elim
      · exact (noAtom 4 (by decide) mark a).elim
    · obtain ⟨_,_,r⟩ := (emCompiler_sharp_literal_child_read V e k i _ q).mp
        ((fl.2 _ _ pc qc).mp left)
      exact (absent 5 (by decide) r).elim
    · exact fun x => all d x dc pd
  · intro all
    refine .inr (.inr ⟨⟨d,dc,pd⟩,?_⟩)
    intro q x qc pq xu
    obtain ⟨l,ql,rq⟩ := (emCompiler_sharp_literal_child_read V e k i _ q).mp
      ((bdy.2 _ _ pc qc).mp pq)
    have eq : q = d := by rw [ql,dj,grammar.1 _ _ _ _ tag rq rd]
    rw [eq]
    exact all x xu

end IU13B2.Dyadic.InternalTree.Loom
