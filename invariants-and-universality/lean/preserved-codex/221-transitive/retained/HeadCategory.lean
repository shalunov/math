import HeadBranch

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}

def Hits (e : Numbering A) (w : Cover M) (n k : ℕ) (x : I → Tape) : Prop :=
  ∃ l : ℕ, ∃ s : Samples A, l ≤ k ∧
    pair (nat n) (pair (nat l) ((maps A (reals Z)).c s)) ∈ w.val ∧ x ∈ cylinder e l s

theorem codedHits (e : Numbering A) (w : Cover M) {s : α → Samples A}
    (hn : Num T x) (hk : Num T y) (hs : V T (fun t => (maps A (reals Z)).c (s t))) :
    D T (fun t => Hits e w (x t) (y t) (arr (s t))) := by
  let S := (maps A (reals Z)).toBox
  let P := T.prod (N Z)
  have l := (Num.last T).up S
  have a := (hs.up (N Z)).up S
  have b := V.snd P S
  have n := (hn.up (N Z)).up S
  have h := (n.v.pairing (l.v.pairing b)).mem (V.const w.property)
  have u := codedCylinder e (r:=fun t : (α × ℕ) × Samples A => s t.1.1)
    (s:=Prod.snd) a b l
  exact D.some (N Z) (D.some S ((l.le ((hk.up _).up S)).and (h.and u)))

theorem Hits.mem {e : Numbering A} {w : Cover M} {n k : ℕ} {s : Samples A}
    {r : I → Tape} (h : Hits e w n k (arr s)) (hr : r ∈ cylinder e k s) :
    r ∈ opens e w n := by
  obtain ⟨l,b,hl,hb,hs⟩ := h
  exact ⟨l,b,hb,through hl hs hr⟩

theorem fromPoint {e : Numbering A} {w : Cover M} {n k : ℕ} {s : Samples A}
    {r : I → Tape} (h : Hits e w n k r) (hr : r ∈ cylinder e k s) :
    Hits e w n k (arr s) := by
  obtain ⟨l,b,hl,hb,hs⟩ := h
  exact ⟨l,b,hl,hb,fun i hi j hj =>
    (hr i (lt_of_lt_of_le hi hl) j (lt_of_lt_of_le hj hl)).symm.trans (hs i hi j hj)⟩

theorem extendAt {e : Numbering A} {i : ℕ} {r : I → Tape}
    (h : r ∈ cylinder e (lengthAt i) (pt e i)) (k : ℕ) :
    ∃ j, Extends e i j ∧ k ≤ lengthAt j ∧ r ∈ cylinder e (lengthAt j) (pt e j) := by
  let l := lengthAt i + k + 1
  obtain ⟨n,hn⟩ := approxCentre e r l
  have lt : lengthAt i < l := by unfold l; omega
  refine ⟨Nat.pair l n,?_⟩
  simp only [Extends,lengthAt,pt,Nat.unpair_pair]
  refine ⟨⟨lt,?_⟩,show k ≤ l by unfold l; omega,hn⟩
  intro a ha b hb
  exact (hn a (lt_trans ha lt) b (lt_trans hb lt)).symm.trans (h a ha b hb)

set_option maxHeartbeats 100000

abbrev req (e : Numbering A) (w v : Cover M) (n i j : ℕ) := Extends e i j ∧
  Hits e w n (lengthAt j) (arr (pt e j)) ∧ Hits e v n (lengthAt j) (arr (pt e j))

theorem code_req (e : Numbering A) (w v : Cover M) :
    D (((N Z).prod (N Z)).prod (N Z)) (fun p => req e w v p.1.1 p.1.2 p.2) := by
  let P := (N Z).prod (N Z)
  have n : Num (P.prod (N Z)) (fun t => t.1.1) := (V.fst (N Z) (N Z)).up (N Z)
  have i := (Num.last (N Z)).up (N Z)
  have j := Num.last P
  have c (u : Cover M) := codedHits (T:=P.prod (N Z)) e u
    (s:=fun p => centre e (Prod.snd p).unpair.2) n j.left (codedCentre e j.right)
  exact (codedExtends e i j).and ((c w).and (c v))

theorem go_req (e : Numbering A) (w v : Cover M)
    (hw : Valid e .category w) (hv : Valid e .category v) (m a : ℕ) :
    ∃ b, req e w v m a b := by
  let L := cylinder e (lengthAt a) (pt e a)
  have op := open_cylinder e (lengthAt a) (pt e a)
  have ne := (hw m).inter_open_nonempty L op ⟨arr (pt e a),fun _ _ _ _ => rfl⟩
  obtain ⟨r,⟨hr,⟨k,s,hs,rs⟩⟩,l,t,ht,rt⟩ :=
    (hv m).inter_open_nonempty _ (op.inter (open_level e w m)) ne
  obtain ⟨b,he,hb,rb⟩ := extendAt (e:=e) (i:=a) (r:=r) hr (k+l)
  exact ⟨b,he,fromPoint (r:=r) (s:=pt e b) (k:=lengthAt b) (n:=m) (w:=w) (e:=e)
    ⟨k,s,(Nat.le_add_right _ _).trans hb,hs,rs⟩ rb,
    fromPoint (r:=r) (s:=pt e b) (k:=lengthAt b) (n:=m) (w:=v) (e:=e)
      ⟨l,t,(Nat.le_add_left _ _).trans hb,ht,rt⟩ rb⟩

theorem meet_category (e : Numbering A) (w v : Cover M)
    (hw : Valid e .category w) (hv : Valid e .category v) :
    ∃ r : Samples A, Good e .category w (arr r) ∧ Good e .category v (arr r) := by
  obtain ⟨c,hc,_,he⟩ := branch (Z:=Z) (fun _ => True) 0 trivial (req e w v) (code_req e w v)
    (fun m a _ => go_req e w v hw hv m a) (fun _ _ _ _ => trivial)
  obtain ⟨r,hr⟩ := limit_point e hc fun m => (he m).1
  exact ⟨r,fun m => Hits.mem (s:=pt e (c (m+1))) (he m).2.1 (hr (m+1)),
    fun m => Hits.mem (s:=pt e (c (m+1))) (he m).2.2 (hr (m+1))⟩

end InternalRHead
