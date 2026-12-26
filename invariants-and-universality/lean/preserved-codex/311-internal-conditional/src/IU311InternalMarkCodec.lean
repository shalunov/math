import IU311InternalRealizeFinite

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 6000

variable {Γ : Type u} {A : Ctx M Γ}

def candidateIndex (M : Model.{u}) (E x : M.obj) :=
  IU622F.least (fun i : N M => read M E i.v = x)

theorem candidateIndex_num {E x : Γ → M.obj} (hE : V A E) (hx : V A x) :
    Num A (fun t => candidateIndex M (E t) (x t)) :=
  IU622F.numLeast ((hE.up.rd (Num.norm (V.last A)).v).eq hx.up)

theorem candidateIndex_read {E x : M.obj} (e : ∃ i : N M, read M E i.v = x) :
    read M E (candidateIndex M E x).v = x :=
  (IU622F.least_spec (((V.const E).rd (Num.norm (V.root M)).v).eq (V.const x)) e).1

def markSlot (M : Model.{u}) (d f : M.obj) (w i : N M) :=
  slotInverse M d f (lo (look w i))
def markDomain (M : Model.{u}) (d f : M.obj) (w : N M) :=
  cut M d fun i => ∃ k : N M, k < lo w ∧ markSlot M d f w k = i
def markAddress (M : Model.{u}) (d f i : M.obj) (w : N M) :=
  IU622F.least fun k : N M => k < lo w ∧ markSlot M d f w k = i
def markGraph (M : Model.{u}) (d f E : M.obj) (w : N M) :=
  tab M (markDomain M d f w) fun i => read M E (hi (look w (markAddress M d f i w))).v

theorem vMarkSlot {d f : M.obj} {w j : Γ → N M} (hw : Num A w) (hj : Num A j) :
    V A (fun t => markSlot M d f (w t) (j t)) :=
  vSlotInverse ((hw.look hj).lo)

theorem dMarkHit {d f : M.obj} {w k : Γ → N M} {i : Γ → M.obj}
    (hw : Num A w) (hk : Num A k) (hi : V A i) :
    D A (fun t => k t < lo (w t) ∧ markSlot M d f (w t) (k t) = i t) :=
  (hk.lt hw.lo).and ((vMarkSlot (d:=d) (f:=f) hw hk).eq hi)

theorem vMarkDomain {d f : M.obj} {w : Γ → N M} (hw : Num A w) :
    V A (fun t => markDomain M d f (w t)) :=
  vCut (V.const d) (.exN (dMarkHit hw.up.up (Num.norm (V.last A.up)) (V.last A).up))

theorem vMarkAddress {d f : M.obj} {w : Γ → N M} {i : Γ → M.obj} (hw : Num A w) (hi : V A i) :
    Num A (fun t => markAddress M d f (i t) (w t)) :=
  IU622F.numLeast (dMarkHit hw.up (Num.norm (V.last A)) hi.up)

theorem vMarkGraph {d f E : M.obj} {w : Γ → N M} (hw : Num A w) :
    V A (fun t => markGraph M d f E (w t)) :=
  vTab (vMarkDomain hw) ((V.const E).rd (hw.up.look (vMarkAddress hw.up (V.last A))).hi.v)

theorem mem_markDomain {d f : M.obj} (w : N M) (i : M.obj) :
    M.mem i (markDomain M d f w) ↔
      M.mem i d ∧ ∃ k : N M, k < lo w ∧ markSlot M d f w k = i :=
  mem_cut _ (.exN (dMarkHit (Num.const w) (Num.norm (V.last (base M))) (V.root M).up)) _

theorem markGraph_spec {d f E : M.obj} (w : N M) :
    On M (markDomain M d f w) (markGraph M d f E w) ∧ ∀ i, M.mem i (markDomain M d f w) →
      read M (markGraph M d f E w) i = read M E (hi (look w (markAddress M d f i w))).v :=
  tab_spec _ ((V.const E).rd ((Num.const w).look (vMarkAddress (Num.const w) (V.root M))).hi.v)

theorem markAddress_hit {d f : M.obj} {i : M.obj} {w : N M}
    (h : M.mem i (markDomain M d f w)) :
    markAddress M d f i w < lo w ∧ markSlot M d f w (markAddress M d f i w) = i :=
  (IU622F.least_spec (dMarkHit (Num.const w) (Num.norm (V.root M)) (V.const i))
    ((mem_markDomain w i).mp h).2).1

/-- Finite colored boards are literally searchable as natural numbers:
pairs of a numbered coordinate and an index in the actual enumerated
supply, rather than external finite sets or coding axioms. -/
theorem encode_finite_mark {d f E a x : M.obj}
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (ha : Small M a) (ad : M.sub a d) (hx : ArrayOn M a x)
    (enumerates : ∀ i, M.mem i a → ∃ k : N M, read M E k.v = read M x i) :
    ∃ w : N M, markDomain M d f w = a ∧ markGraph M d f E w = x := by
  obtain ⟨n,p,r⟩ := finite_roster ha
  let digit (i : N M) := cp (asN M (read M f (read M p i.v)))
    (candidateIndex M E (read M x (read M p i.v)))
  let w := IU823FO.tab n digit
  let key := (V.const p).rd (Num.norm (V.root M)).v
  have ins : Inside digit := graph_exists
    ((Num.norm ((V.const f).rd key)).cp (candidateIndex_num (V.const E) ((V.const x).rd key)))
  have size : lo w = n := lo_tab _ _
  have code_at (i : N M) (hi : i < n) : look w i = digit i := look_tab ins hi
  have at_a (i : N M) (hi : i < n) : M.mem (read M p i.v) a := (r.range _).mpr ⟨i.v,hi,rfl⟩
  have sl (i : N M) (hi : i < n) : markSlot M d f w i = read M p i.v := by
    unfold markSlot
    rw [code_at _ hi]
    unfold digit
    rw [lo_cp]
    exact slotInverse_value fi (ad _ (at_a i hi)) (fn' _ (ad _ (at_a i hi)))
  have ed : markDomain M d f w = a := by
    apply M.ext
    intro i
    rw [mem_markDomain,size]
    refine ⟨?_,?_⟩
    · rintro ⟨_,k,hk,e⟩
      exact (r.range _).mpr ⟨k.v,hk,(sl k hk).symm.trans e⟩
    · intro iA
      obtain ⟨k,hk,e⟩ := (r.range _).mp iA
      let j : N M := ⟨k,bounded_nat n _ hk⟩
      exact ⟨ad _ iA,j,hk,(sl j hk).trans e⟩
  refine ⟨w,ed,On.ext (ed ▸ (markGraph_spec (d:=d) (f:=f) (E:=E) w).1) hx.1 (fun i hi => ?_)⟩
  have h := markGraph_spec (d:=d) (f:=f) (E:=E) w
  have hdom : M.mem i (markDomain M d f w) := ed.symm ▸ hi
  obtain ⟨lt,eq⟩ := markAddress_hit hdom
  rw [size] at lt
  rw [h.2 _ hdom,code_at _ lt]
  unfold digit
  rw [hi_cp,← sl _ lt,eq]
  exact candidateIndex_read (enumerates i hi)

theorem padded_union_candidates {n t : M.obj} (hn : M.mem n M.omega) (ht : Vector M n t) :
    ∃ E, Pad M E ∧ ∀ x, Seen M n t x ↔
      M.mem x (Cantor M) ∧ ∃ j : N M, read M E j.v = x := by
  obtain ⟨p,_,seq⟩ := tuple_pads ht hn
  let value (j : M.obj) := if M.mem (lo (asN M j)).v n then
    read M (read M p (lo (asN M j)).v) (hi (asN M j)).v
    else blank M
  have hdef : V (base M) value := by unfold value; apply V.ite <;> obj311
  obtain ⟨E,e,readE⟩ := map_exists M.omega hdef
  refine ⟨E,⟨e,fun i hi => ?_⟩,fun x => ⟨?_,?_⟩⟩
  · rw [readE i hi]
    unfold value
    split
    · rename_i h
      exact (seq _ h).1.2 _ (IU823FO.hi _).ok
    · exact (letter_iff _ _).mpr (.inr rfl)
  · rintro ⟨i,hi,hx⟩
    obtain ⟨xr,k,ek⟩ := ((seq i hi).2 _).mp hx
    let j := cp (⟨i,bounded_nat ⟨n,hn⟩ i hi⟩ : N M) k
    refine ⟨xr,j,?_⟩
    rw [readE _ j.ok]
    unfold value j
    rw [asN_v,lo_cp,hi_cp]
    exact (ite_eq_left hi).trans ek
  · rintro ⟨xr,j,e'⟩
    have o := readE _ j.ok
    unfold value at o
    rw [asN_v] at o
    by_cases h : M.mem (lo j).v n
    · rw [ite_eq_left h] at o
      exact ⟨_,h,((seq _ h).2 _).mpr ⟨xr,hi j,o.symm.trans e'⟩⟩
    · rw [ite_eq_right h] at o
      exact (blank_invalid M ((e'.symm.trans o) ▸ xr)).elim

end IU311Internal

#print axioms IU311Internal.encode_finite_mark
#print axioms IU311Internal.padded_union_candidates
