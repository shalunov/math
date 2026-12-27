import IU222JointGain
import IU222PrefixTable
import IU222CertifiedBorelIndex

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding

variable {G : M.obj} {x C E r s u : Real M} {n i : N M}

def value (G : M.obj) (r : Real M) := view M (read M G r.v)

theorem valueD (G : M.obj) : SignalD M (value G) :=
  fun b => RV.view ((V.const G).rd b.v)

theorem value_eq (h : Borel G C) {v : Real M} (g : Rel G r v) :
    value G r = v := by
  have q : read M G r.v = v.v := by
    apply pick_spec (p:=M.atPair G r.v) g
    intro a ha
    obtain ⟨z,b,e,_⟩ := (h.1 _).mp ha
    obtain ⟨l,t⟩ := op_inj (M:=M) e
    have m : Rel G r b := by rw [Rel,← t]; exact ha
    exact t.trans (h.2.2 r b v m g)
  rw [value,q,view_eq]

theorem good_value (h : Borel G C) (a : ¬ AllOpen E r) :
    GoodAt G E r (value G r) := by
  obtain ⟨v,t⟩ := h.2.1 r
  rw [value_eq h t]
  exact ⟨a,t⟩

def rep (G : M.obj) (r : Real M) (i : N M) := stripe (value G r) i

theorem repD (G : M.obj) {r : Γ → Real M} {i : Γ → N M}
    (a : RV A r) (b : Num A i) : RV A (fun t => rep G (r t) (i t)) :=
  stripeD (valueD G a) b

def mate (G : M.obj) (n : N M) (r s : Real M) (i : N M) :=
  minim (fun j => j < n ∧ degree (rep G r i) = degree (rep G s j))

theorem mateD (G : M.obj) (n : N M) {r s : Γ → Real M} {i : Γ → N M}
    (a : RV A r) (b : RV A s) (c : Num A i) :
    Num A (fun t => mate G n (r t) (s t) (i t)) := by
  let j := Num.norm (V.last A)
  exact minD (P:=fun t j => j < n ∧ degree (rep G (r t) (i t)) = degree (rep G (s t) j))
    ((j.lt (Num.const _)).and
      ((V.degree (repD G a.up c.up)).eq (V.degree (repD G b.up j))))

def Edge (x E r s : Real M) :=
  ¬AllOpen E r ∧ ¬AllOpen E s ∧ degree (join x r) = degree (join x s)

theorem Edge.rev (a : Edge x E r s) : Edge x E s r := ⟨a.2.1,a.1,a.2.2.symm⟩
theorem Edge.comp (a : Edge x E r s) (b : Edge x E s u) : Edge x E r u :=
  ⟨a.1,b.2.1,a.2.2.trans b.2.2⟩

theorem matching (o : Obstruction x n G C E) (a : Edge x E r s) (l : i < n) :
    mate G n r s i < n ∧ degree (rep G r i) = degree (rep G s (mate G n r s i)) := by
  let B := fun j => j < n ∧ degree (rep G r i) = degree (rep G s j)
  have b : LocalPred M B := fun j => (j.lt (Num.const _)).and
    ((V.const _).eq (V.degree (repD G (RV.const _) j)))
  exact (min_spec b (o.invariant _ _ _ _ (good_value o.borel a.1)
    (good_value o.borel a.2.1) a.2.2 _ l)).1

theorem inverse_match (o : Obstruction x n G C E) (a : Edge x E r s) (l : i < n) :
    mate G n s r (mate G n r s i) = i := by
  obtain ⟨j,h⟩ := matching o a l
  obtain ⟨k,g⟩ := matching o a.rev j
  exact o.distinct _ _ (good_value o.borel a.1) _ _ k l (h.trans g).symm

theorem compose_match (o : Obstruction x n G C E) (a : Edge x E r s)
    (b : Edge x E s u) (l : i < n) :
    mate G n s u (mate G n r s i) = mate G n r u i := by
  obtain ⟨j,h⟩ := matching o a l
  obtain ⟨k,g⟩ := matching o b j
  obtain ⟨m,v⟩ := matching o (a.comp b) l
  exact o.distinct _ _ (good_value o.borel b.2.1) _ _ k m ((h.trans g).symm.trans v)

def instruction (G : M.obj) (n : N M) (r s : Real M) (i t : N M) :=
  let j := mate G n r s i
  minim (Tagged (cp j t) (rep G r i) (rep G s j))

theorem instructionD (G : M.obj) (n : N M) {r s : Γ → Real M} {i t : Γ → N M}
    (a : RV A r) (b : RV A s) (c : Num A i) (v : Num A t) :
    Num A (fun z => instruction G n (r z) (s z) (i z) (t z)) := by
  let j := mateD G n a b c
  exact minD (P:=fun z => Tagged (cp (mate G n (r z) (s z) (i z)) (t z))
    (rep G (r z) (i z)) (rep G (s z) (mate G n (r z) (s z) (i z))))
    (taggedD (j.cp v).up (Num.norm (V.last _)) (repD G a c).up (repD G b j).up)

/-- A genuine least index with finite certificates on every query,
carrying both the matched child label and its auxiliary tag. -/
theorem certified (o : Obstruction x n G C E) (a : Edge x E r s)
    (l : i < n) (t : N M) :
    let j := mate G n r s i
    Smallest (Tagged (cp j t) (rep G r i) (rep G s j)) (instruction G n r s i t) := by
  let j := mate G n r s i
  have h : TLe (rep G s j) (rep G r i) := ((degree_eq _ _).mp (matching o a l).2).2
  obtain ⟨c,v⟩ := (least_tagged (cp j t) _ _).mp h
  exact min_spec (fun u => taggedD (Num.const _) u (RV.const _) (RV.const _)) ⟨c,v.1⟩

theorem single_readout (o : Obstruction x n G C E) (a : Edge x E r s)
    (l : i < n) (t : N M) :
    let j := mate G n r s i
    let c := instruction G n r s i t
    lo (lo c) = j ∧ hi (lo c) = t ∧ Recognizes (rep G r i) (rep G s j) (hi c) := by
  obtain ⟨h,g⟩ := (certified o a l t).1
  exact ⟨by rw [h,lo_cp],by rw [h,hi_cp],g⟩

/-- The same Borel decoder works for every genuine edge and every
tag, including those indexed by nonstandard numbers. -/
theorem decoder_bank (o : Obstruction x n G C E) :
    ∃ D : Real M, ∃ H : M.obj, Borel H D ∧
      ∀ r s, Edge x E r s → ∀ i, i < n → ∀ t, ∀ b : Real M,
        (∀ k, bit b k = 1 ↔ k = instruction G n r s i t) →
        Rel H (join (rep G r i) b) (rep G s (mate G n r s i)) := by
  obtain ⟨D,H,h,e⟩ := borel_decoder M
  refine ⟨D,H,h,fun r s a i l t b u => (e _ _ _).mpr ?_⟩
  exact fun k => (recognizes_readback (certified o a l t).1.2 u k).symm

end IU222FO.Decode
