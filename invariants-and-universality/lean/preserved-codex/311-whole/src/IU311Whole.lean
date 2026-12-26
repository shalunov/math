import IU311SectionsFinal
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {I ar L J len O P K : M.obj}

/-- Read the generic ordinal directly from an instance of the mixed board.
This keeps the bank fixed throughout the support and list arguments. -/
theorem mixed_reply (mix : OnMixedCopy M I ar L J len O P K) {j : M.obj} (hj : M.mem j J)
    (q : N M) (a : read M len j = (lo q).v) (t : M.obj)
    (ht : Vector M (lo q).v t) (it : Injects M (lo q).v t)
    (ct : patternColumns M q = shapeRoster M (lo q).v t) :
    GenericReply M (patternDomain M q) (lo q).v (read M O j) (patternLayout M q)
      (read M (read M O j) (act M (build M (rawBank M P)) (lo q).v t)) := by
  obtain ⟨_,hx⟩ := mix.2.1 q t ht ct (view M M.empty)
  obtain ⟨_,gb,rb⟩ := hx.2.1 j hj a
  rw [raw_observed mix.1 ht it hx.1] at rb
  rwa [rb]

theorem mixed_readout (ad : AD M) (fam : Family M I ar L (Xh M))
    (ord : Family M J len O M.Ordinal) (mix : OnMixedCopy M I ar L J len O P K) :
    OrdinalAnswers M J len O (build M (rawBank M P)) ∧
    ∀ r, M.mem r (Cantor M) → ¬ Occurs M I ar L (build M (rawBank M P)) (read M K r) := by
  constructor
  · intro j hj t u ht hu it iu same
    let n : N M := ⟨read M len j,(ord.2.2.2 j hj).1⟩
    obtain ⟨q,lq,hq⟩ := pattern_real_shape (n:=n) (t:=t)
    have a : read M len j = (lo q).v := (congrArg N.v lq).symm
    have ct : patternColumns M q = shapeRoster M (lo q).v t := by rw [lq]; exact hq
    have cu : patternColumns M q = shapeRoster M (lo q).v u := by
      rw [lq]
      exact hq.trans (same_shapeRoster same)
    have gt := mixed_reply mix hj q a t (a ▸ ht) (a ▸ it) ct
    have gu := mixed_reply mix hj q a u (a ▸ hu) (a ▸ iu) cu
    have cat := marked_category_of_AD ad (empty_mark M (patternDomain M q))
      (pattern_numbered q).1 (pattern_numbered q).2
    obtain ⟨_,_,_,lt,lu⟩ := meet_two cat (whole_patch (empty_mark M (patternDomain M q))) gt.2 gu.2
    rw [a]
    exact lt.symm.trans lu
  · intro r hr
    obtain ⟨z,rfl⟩ := (real_iff _ _).mp hr
    rintro ⟨i,hi,t,ht,it,hit⟩
    let n : N M := ⟨read M ar i,(fam.2.2.2 i hi).1⟩
    obtain ⟨q,lq,hq⟩ := pattern_real_shape (n:=n) (t:=t)
    have a : read M ar i = (lo q).v := (congrArg N.v lq).symm
    have ct : patternColumns M q = shapeRoster M (lo q).v t := by rw [lq]; exact hq
    rw [InList,a] at hit
    rw [a] at ht it
    obtain ⟨_,hx⟩ := mix.2.1 q t ht ct z
    apply hx.2.2.2 i hi
    rwa [listAtPattern_matches a _ hx.1.1,raw_observed mix.1 ht it hx.1]

/-- One copy, internal ZF + AD arm of the printed Theorem 3.1.1. -/
theorem printed_canonical_3_1_1 (M : Model.{u}) (ad : AD M) : Printed311AD M := by
  intro I ar L J len O fam ord
  obtain ⟨P,K,mix⟩ := actual_mixed_copy ad fam ord
  obtain ⟨Q,Z,raw,bank⟩ := simultaneous_cells ad fam.1 ar L (build M (rawBank M P))
  obtain ⟨bg,cg⟩ := rawSupply mix.1
  obtain ⟨bh,ch⟩ := rawSupply raw
  obtain ⟨ans,omitted⟩ := mixed_readout ad fam ord mix
  exact ⟨_,_,twice_copy bg cg bh ch,twice_ordinal bh ans,
    ⟨K,mix.1.extra,fun r hr ho => omitted r hr (twice_occurs bh ho)⟩,
    fun _ occ => composed_support mix fam bh occ,cell_laws ad mix fam raw bank⟩

theorem internal_owner : InternalOwner.{u} := printed_canonical_3_1_1

theorem ordinal_via_printed : OrdinalOnly.{u} := consumer_projection internal_owner

end IU311Internal

#print axioms IU311Internal.printed_canonical_3_1_1
#print axioms IU311Internal.internal_owner
#print axioms IU311Internal.ordinal_via_printed
