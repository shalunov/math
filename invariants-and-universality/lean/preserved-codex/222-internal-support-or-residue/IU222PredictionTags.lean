import IU222EdgeTables

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine

/-- Predictor arguments are the label, a component index, the observed
representative and an actual input word strictly before the query. -/
def PredictorD (M : Model.{u}) (D₀ : N M → N M → Real M → N M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {r : Γ → Real M},
    Num A i → Num A j → RV A r → Num A k →
      Num A (fun t => D₀ (i t) (j t) (r t) (k t))

variable {G : M.obj} {T : N M → Real M → N M}
    {D₀ : N M → N M → Real M → N M → N M}

def Accurate (G : M.obj) (T : N M → Real M → N M)
    (D₀ : N M → N M → Real M → N M → N M) (i : N M) (r : Real M) (b : N M) :=
  ∀ j, b ≤ j → D₀ i (T i r) (rep G r i) (Cyl r j) = bit r j

def startAt (G : M.obj) (T : N M → Real M → N M)
    (D₀ : N M → N M → Real M → N M → N M) (i : N M) (r : Real M) :=
  minim (Accurate G T D₀ i r)

def ticket (G : M.obj) (T : N M → Real M → N M)
    (D₀ : N M → N M → Real M → N M → N M) (i : N M) (r : Real M) :=
  cp (bit r 0) (cp (T i r) (Cyl r (startAt G T D₀ i r)))

theorem accurateD (G : M.obj) (t : Indices M T) (d : PredictorD M D₀)
    {i b : Γ → N M} {r : Γ → Real M} (v : Num A i) (a : RV A r) (h : Num A b) :
    D A (fun z => Accurate G T D₀ (i z) (r z) (b z)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (h.up.le j).imp ((d v.up (t v a).up (repD G a v).up
    (cylD a.up j)).eq (bitD a.up j))

theorem ticketD (G : M.obj) (t : Indices M T) (d : PredictorD M D₀) :
    Indices M (ticket G T D₀) := by
  intro Γ A i r v a
  have b := minD (P:=fun z => Accurate G T D₀ (i z) (r z))
    (accurateD G t d v.up a.up (Num.norm (V.last _)))
  exact (bitD a (Num.const _)).cp ((t v a).cp (cylD a b))

theorem tag_bit (n i : N M) : bit (tag n) i = if i < n then 1 else 0 := by
  have h := (Computes.ident (o:=bit (tag n))).iflt
    (Computes.kon n) (Computes.kon 1) (Computes.kon 0)
  rw [tag,h.1.bit_tape]
  split <;> simp

theorem tag_eq {m n : N M} (e : tag m = tag n) : m = n := by
  have l {a b : N M} (h : tag a = tag b) : a ≤ b := by
    apply (total _ _).resolve_right
    intro p
    have q := congrArg (fun r => bit r b) h
    simp only [tag_bit,ite_eq_left p,ite_eq_right (ir b)] at q
    exact nz q
  exact anti (l e) (l e.symm)

theorem record_eq {a b : Real M} {i j t u : N M}
    (h : record a i t = record b j u) : stripe a i = stripe b j ∧ t = u := by
  unfold record at h
  constructor
  · apply Real.by_bit
    intro k
    rw [← (join_spec (stripe a i) (tag t) k).1,h,(join_spec _ _ k).1]
  apply tag_eq
  apply Real.by_bit
  intro k
  rw [← (join_spec (stripe a i) (tag t) k).2,h,(join_spec _ _ k).2]

/-- The last mistake bound is an arbitrary internal number. Use the
model's least differing bit, including for nonstandard disagreements. -/
theorem ticket_injective (t : Indices M T) (d : PredictorD M D₀)
    {i : N M} {r s : Real M}
    (a : ∃ b, Accurate G T D₀ i r b) (b : ∃ b, Accurate G T D₀ i s b)
    (h : received G (ticket G T D₀) i r = received G (ticket G T D₀) i s) :
    r = s := by
  obtain ⟨v,w⟩ := record_eq h
  have u : rep G r i = rep G s i := v
  obtain ⟨e,g⟩ := cp_inj (cp_inj w).2
  have l := congrArg lo g
  simp only [Cyl,lo_tab] at l
  rw [← l] at g
  have q := cyl_agree g
  have p : Accurate G T D₀ i r (startAt G T D₀ i r) :=
    (min_spec (fun k => accurateD G t d (Num.const _) (RV.const _) k) a).1
  have y : Accurate G T D₀ i s (startAt G T D₀ i s) :=
    (min_spec (fun k => accurateD G t d (Num.const _) (RV.const _) k) b).1
  rw [← l] at y
  apply Real.by_bit
  intro j
  apply byContradiction
  intro err
  obtain ⟨k,f,c⟩ := Machine.least (P:=fun k => ¬bit r k = bit s k)
    ((bitD (RV.const _) (Num.norm (V.root M))).eq
      (bitD (RV.const _) (Num.norm (V.root M)))).neg ⟨j,err⟩
  have z : startAt G T D₀ i r ≤ k := (total _ _).resolve_right fun a => f (q k a)
  have same : Agree r s k := fun m l => not_not.mp (c m l)
  apply f
  rw [← p k z,← y k z,e,u,cyl_eq same]

def Revealed (G : M.obj) (n : N M) (T : N M → Real M → N M)
    (D₀ : N M → N M → Real M → N M → N M) (r : Real M) :=
  ∀ i, i < n → ∃ b, Accurate G T D₀ i r b

theorem revealedD (G : M.obj) (n : N M) (t : Indices M T) (d : PredictorD M D₀) :
    Region M (Revealed G n T D₀) := by
  intro Γ A r a
  apply D.allN
  let i := Num.norm (V.last A)
  apply D.imp (i.lt (Num.const _))
  apply D.exN
  exact accurateD G t d i.up a.up.up (Num.norm (V.last _))

/-- On the eventual-prediction region the simultaneous transition
table reads only the actual received records, with no inverse supplied. -/
theorem revealed_tables (ad : AD M) (x E : Real M) (G : M.obj) (n : N M)
    {F : N M → Real M → Real M} (f : Signals M F) (t : Indices M T)
    (d : PredictorD M D₀) (m k : N M) :
    ∃ B, Thin (TableMiss x E G n m F (received G (ticket G T D₀))
      (ticket G T D₀) (Revealed G n T D₀) B) k :=
  tagged_tables ad x E G n (revealedD G n t d) f (ticketD G t d)
    (fun i l _ _ a b => ticket_injective t d (a i l) (b i l)) m k

end IU222FO.Decode
