import IU222ConditionalDigits

/-! The canonical maximizing finite block for the actual tape and
observation, and the exact advancing block identity. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 6200

def BlockAt (x : Real M) (n width word : N M) :=
  ∀ i, i < width → bit x (plus n i) = bool (look word i)

def BlockCell (G : M.obj) (o x : Real M) (m n width word : N M) (z : Real M) :=
  Cell G o x m n z ∧ BlockAt z n width word

def blockMass (G : M.obj) (o x : Real M) (m n L width word : N M) :=
  size (BlockCell G o x m n width word) L

theorem blockAtD {Γ : Type u} {C : Ctx M Γ} {x : Γ → Real M}
    {n w t : Γ → N M} (a : RV C x) (b : Num C n) (k : Num C w) (l : Num C t) :
    D C (fun z => BlockAt (x z) (n z) (w z) (t z)) := by
  apply D.allN
  let i := Num.norm (V.last C)
  exact (i.lt k.up).imp ((bitD a.up (b.up.add i)).eq (l.up.look i).bool)

theorem blockCellD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x z : Γ → Real M} {m n w t : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (wi : Num C w) (v : Num C t)
    (r : RV C z) :
    D C (fun y => BlockCell (G y) (o y) (x y) (m y) (n y) (w y) (t y) (z y)) :=
  (cellD g a x₀ l k r).and (blockAtD r k wi v)

theorem blockMassD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x : Γ → Real M} {m n L w t : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (h : Num C L) (wi : Num C w) (v : Num C t) :
    Num C (fun y => blockMass (G y) (o y) (x y) (m y) (n y) (L y) (w y) (t y)) := by
  unfold blockMass size
  apply countD
  unfold Family slice
  let j := Num.norm (V.last C)
  apply D.exR
  let z := RV.view (V.last C.up)
  exact (j.up.eq (cylD z h.up.up)).and
    (blockCellD g.up.up a.up.up x₀.up.up l.up.up k.up.up wi.up.up v.up.up z)

theorem levelD' {Γ : Type u} {C : Ctx M Γ} {w t : Γ → N M}
    (h : Num C w) (k : Num C t) : D C (fun p => Level (w p) (t p)) := by
  apply D.exR
  exact k.up.eq (cylD (RV.view (V.last C)) h.up)

def Pointed (G : M.obj) (o x : Real M) (m n L width word : N M) :=
  Level width word ∧ ∀ v, Level width v →
    blockMass G o x m n L width v ≤ blockMass G o x m n L width word

theorem pointedD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x : Γ → Real M} {m n L w t : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (h : Num C L) (wi : Num C w) (v : Num C t) :
    D C (fun y => Pointed (G y) (o y) (x y) (m y) (n y) (L y) (w y) (t y)) := by
  unfold Pointed
  apply D.and (levelD' wi v)
  apply D.allN
  let j := Num.norm (V.last C)
  exact (levelD' wi.up j).imp
    ((blockMassD g.up a.up x₀.up l.up k.up h.up wi.up j).le
      (blockMassD g.up a.up x₀.up l.up k.up h.up wi.up v.up))

theorem maximizer_exists (G : M.obj) (o x : Real M) (m n L width : N M) :
    ∃ w, Pointed G o x m n L width w := by
  let P := fun k => ∃ w, Level width w ∧ k ≤ blockMass G o x m n L width w
  have d : LocalPred M P := by
    intro Γ C k hk
    apply D.exN
    let j := Num.norm (V.last C)
    exact (levelD' (Num.const width) j).and
      (hk.up.le (blockMassD (V.const G) (RV.const o) (RV.const x) (Num.const m)
        (Num.const n) (Num.const L) (Num.const width) j))
  have b : Bounded P := by
    refine ⟨S (pow L),fun k ⟨w,_,e⟩ => ?_⟩
    exact ltS.mpr (ll e (size_le (fun z => blockCellD (V.const G) (RV.const o) (RV.const x)
        (Num.const m) (Num.const n) (Num.const width) (Num.const w) z) L))
  obtain ⟨k,⟨w,ok,u⟩,v⟩ := max_index d
    (show P 0 from ⟨Cyl x width,⟨x,rfl⟩,zle _⟩) b
  refine ⟨w,ok,fun t ht => ?_⟩
  exact ll ((total _ _).resolve_right (fun e => v ⟨t,ht,Sle.mpr e⟩)) u

def LeastPointed (G : M.obj) (o x : Real M) (m n L width word : N M) :=
  Pointed G o x m n L width word ∧
    ∀ v, v < word → ¬ Pointed G o x m n L width v

theorem leastPointedD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x : Γ → Real M} {m n L w t : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (h : Num C L) (wi : Num C w) (v : Num C t) :
    D C (fun y => LeastPointed (G y) (o y) (x y) (m y) (n y) (L y) (w y) (t y)) := by
  apply D.and (pointedD g a x₀ l k h wi v)
  apply D.allN
  let j := Num.norm (V.last C)
  exact (j.lt v.up).imp (pointedD g.up a.up x₀.up l.up k.up h.up wi.up j).neg

def pointedWord (G : M.obj) (o x : Real M) (m n L width : N M) :=
  pick 0 (LeastPointed G o x m n L width)

theorem pointedWord_spec (G : M.obj) (o x : Real M) (m n L width : N M) :
    LeastPointed G o x m n L width (pointedWord G o x m n L width) := by
  obtain ⟨w,h⟩ := IU823FO.Machine.least
    (P := fun v => Pointed G o x m n L width v)
    (pointedD (V.const G) (RV.const o) (RV.const x) (Num.const m) (Num.const n)
      (Num.const L) (Num.const width) (Num.norm (V.root M)))
    (maximizer_exists G o x m n L width)
  have v : LeastPointed G o x m n L width w := h
  unfold pointedWord
  rw [pick_spec v (fun j jh => ((total j w).resolve_right
    (fun e => jh.2 _ e v.1)).resolve_right (fun e => v.2 _ e jh.1))]
  exact v

theorem pointedWordD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x : Γ → Real M} {m n L w : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (h : Num C L) (wi : Num C w) :
    Num C (fun y => pointedWord (G y) (o y) (x y) (m y) (n y) (L y) (w y)) :=
  Num.pick (leastPointedD g.up a.up x₀.up l.up k.up h.up wi.up (Num.norm (V.last C)))

/-- One actual internal table simultaneously gives canonical maximizing
    finite alphabets at every query. It is not an eventual predictor. -/
theorem pointed_word_table (G : M.obj) (o x : Real M) :
    ∃ f : M.obj, ∀ m n L w : N M,
      val M f (cp m (cp n (cp L w))) = pointedWord G o x m n L w := by
  let i := Num.norm (V.root M)
  obtain ⟨f,e⟩ := graph_exists (t := fun i =>
      pointedWord G o x (lo i) (lo (hi i)) (lo (hi (hi i))) (hi (hi (hi i))))
    (pointedWordD (V.const G) (RV.const o) (RV.const x) i.lo i.hi.lo i.hi.hi.lo i.hi.hi.hi)
  refine ⟨f,fun m n L w => ?_⟩
  rw [e.fun_eq]
  simp

def blockTail (x : Real M) (n : N M) := tape (fun i => bit x (plus n i))

theorem blockTail_bit (x : Real M) (n i : N M) : bit (blockTail x n) i = bit x (plus n i) := by
  have e : Inside (fun i => bit x (plus n i)) := graph_exists
    (bitD (RV.const x) ((Num.const n).add (Num.norm (V.root M))))
  unfold blockTail
  rw [e.bit_tape,bit_bool]

/-- Exact advancement by an arbitrary genuine internally finite
    block, using the actual sampled input word rather than a free
    comparison array. -/
theorem advancing_block (G : M.obj) (o x : Real M) (m n L width : N M) :
    blockMass G o x m n L width (Cyl (blockTail x n) width) =
      mass G o x m (plus n width) L := by
  have k (i : N M) (hi : i < width) :
      bool (look (Cyl (blockTail x n) width) i) = bit x (plus n i) := by
    have u := own (blockTail x n) width
    have len : lo (Cyl (blockTail x n) width) = width := by unfold Cyl; exact lo_tab _ _
    rw [← blockTail_bit]
    exact (u _ (len.symm ▸ hi)).symm
  unfold blockMass mass
  congr 1
  funext y
  apply propext
  constructor
  · intro h
    refine ⟨h.1.1,fun i hi => ?_⟩
    rcases IU823FO.split_sum n width i hi with e|⟨j,hj,rfl⟩
    · exact h.1.2 i e
    · exact (h.2 j hj).trans (k _ hj)
  · intro h
    refine ⟨⟨h.1,h.2.mono (leP _ _)⟩,fun i hi => ?_⟩
    exact (h.2 _ (strictR _ hi)).trans (k _ hi).symm

end IU222FO.DigitPredictor
