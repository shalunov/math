import RR.ModelBump

/-! Exact fair counting for a prescribed model-finite number of
positions on one source column. The injection overwrites those positions
by a free word and recovers the original from the prescribed bits. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y : Γ → Real M}
variable {r s a b B : Real M} {c d n m u v w z : N M}

def extent (c m : N M) := S (cp c m)

theorem included (e : extent c m ≤ n) (h : u < m) : cp c u < n :=
  tll (ltS.mpr (cpMono (refl _) (.inr h))) e

theorem restricted (e : extent c m ≤ n) (h : Agree a b n) :
    Agree (column a c) (column b c) m := by
  intro i l
  rw [column_bit,column_bit,h _ (included e l)]

def slot (c m z : N M) := z = cp c (hi z) ∧ hi z < m

def fill (a r : Real M) (c m : N M) :=
  tape (fun z => if slot c m z then bit r (hi z) else bit a z)

theorem fillD (a : RV A x) (r : RV A y) (c m : N M) :
    RV A (fun z => fill (x z) (y z) c m) := by
  apply FnV.tape
  let t := Num.norm (V.last A)
  exact Num.cond (p:=fun z => slot c m (asN M z.2)) ((t.eq ((Num.const c).cp t.hi)).and (t.hi.lt (Num.const m)))
    (bitD r.up t.hi) (bitD a.up t)

theorem fill_spec (a r : Real M) (c m z : N M) :
    bit (fill a r c m) z = if slot c m z then bit r (hi z) else bit a z := by
  let t := Num.norm (V.root M)
  have h : Inside (fun z => if slot c m z then bit r (hi z) else bit a z) :=
    graph_exists (Num.cond (p:=fun z => slot c m (asN M z)) ((t.eq ((Num.const c).cp t.hi)).and (t.hi.lt (Num.const m)))
      (bitD (RV.const r) t.hi) (bitD (RV.const a) t))
  rw [fill,h.bit_tape]
  split <;> exact bit_bool _ _

theorem fill_inj (e : extent c m ≤ n)
    (u : Agree (column a c) (column b c) m)
    (h : Agree (fill a r c m) (fill b s c m) n) :
    Agree a b n ∧ Agree r s m := by
  constructor
  · intro i l
    by_cases g : slot c m i
    · have t := u _ g.2
      rw [column_bit,column_bit,← g.1] at t
      exact t
    have y := h _ l
    rwa [fill_spec,fill_spec,ite_eq_right g,ite_eq_right g] at y
  intro i l
  have t := h _ (included e l)
  simpa only [fill_spec,slot,hi_cp,l,and_self,ite_true] using t

theorem equal_words (g : Level n u) (h : Level n v) (a : Agree (sample u) (sample v) n) :
    u = v :=
  ((level_iff _ _).mp g).trans ((cyl_eq a).trans ((level_iff _ _).mp h).symm)

theorem column_cost {P : N M → Prop} (p : LocalPred M P)
    (d : Card P (count P)) (l : ∀ w, P w → Level n w) (e : extent c m ≤ n)
    (u : ∀ w z, P w → P z → Agree (column (sample w) c) (column (sample z) c) m) :
    stretch (count P) m ≤ pow n := by
  let f := fun i => Cyl (fill (sample (lo i)) (sample (hi i)) c m) n
  let i := Num.norm (V.root M)
  have a : Inside f := graph_exists (cylD (fillD (sampleD i.lo) (sampleD i.hi) c m) (Num.const n))
  apply (copy_count p d m).le (level_count n) a (fun _ _ => ⟨_,rfl⟩)
  rintro _ _ ⟨w,r,rfl,h,k⟩ ⟨z,s,rfl,j,t⟩ b
  simp only [f,lo_cp,hi_cp] at b
  have x := fill_inj (r:=sample r) (s:=sample s) e (u w z h j)
    (agreeCyl (by rw [b]; exact own _ _))
  rw [equal_words (l w h) (l z j) x.1,equal_words k t x.2]

def Same (B : Real M) (c i m : N M) (x : Real M) :=
  ∃ r, Tied B i r ∧ Agree r (column x c) m

theorem sameD (B : Real M) (c : N M) (a : Num A i) (b : Num A j) (d : RV A x) :
    D A (fun z => Same B c (i z) (j z) (x z)) := by
  apply D.exR
  let r := RV.view (V.last A)
  exact (tiedD B a.up r).and (agreeD r (columnD d.up (Num.const c)) b.up)

theorem column_ties (h : Coordinates B) (c : N M) :
    ∃ L, Small L ∧ ∀ x, ¬AllOpen L x → ∀ i,
      (∃ n, Sees B i 0 (column x c) n) ∨ ∃ n, Sees B i 1 (column x c) n := by
  let P := fun j w => ∃ i, lo w = extent c (plus j (S i)) ∧
    Same B c i (plus j (S i)) (sample w)
  obtain ⟨L,b⟩ := mark_set P (by
    apply D.exN
    let i := Num.norm (V.last (base M))
    let t := (Num.norm (V.root M)).up
    let m := t.lo.add i.s
    exact (t.hi.lo.eq ((Num.const c).cp m).s).and (sameD B c i m (sampleD t.hi)))
  refine ⟨L,(small_iff _).mpr ?_,?_⟩
  · intro j n
    let Q := fun i w => Level n w ∧ extent c (plus j (S i)) ≤ n ∧
      Same B c i (plus j (S i)) (sample w)
    have f : SeqDef M Q := by
      intro Γ A i w u v
      let m := (Num.const j).add u.s
      exact (levelD (Num.const n) v).and ((((Num.const c).cp m).s.le (Num.const n)).and
        (sameD B c u m (sampleD v)))
    have y (i) : stretch (count (Q i)) (plus j (S i)) ≤ pow n := by
      have g (w) (a : Q i w) := a.1
      have d := finite_level (f.row i) g
      by_cases t : extent c (plus j (S i)) ≤ n
      · apply column_cost (f.row i) d g t
        rintro w v ⟨_,_,r,p,a⟩ ⟨_,_,s,q,b⟩
        obtain rfl := tie_unique h p q
        exact fun _ l => (a _ l).symm.trans (b _ l)
      rw [(Card.zero (P:=Q i) (fun _ a => t a.2.1)).value,zero_stretch]
      exact zle _
    apply geom_cover (hit_count _ _ _) (hit_pred _ _ _) f (fun _ _ v => v.1) y
    rintro _ ⟨x,rfl,w,g,a,t⟩
    obtain ⟨i,r,_,p,l⟩ := (b _ _).mp a
    refine ⟨i,⟨x,rfl⟩,r ▸ g,_,p,?_⟩
    have v := (sample_mem w).same t
    rw [r] at v
    have t₁ := restricted (refl _) v
    have t₂ := restricted (show extent c (plus j (S i)) ≤ n from r ▸ g)
      (agreeCyl (sample_mem (Cyl x n)))
    exact fun _ u => (l _ u).trans ((t₁ _ u).trans (t₂ _ u))
  intro x u i
  apply Classical.byContradiction
  intro bad
  have a : Tied B i (column x c) := fun n =>
    ⟨fun z => bad (.inl ⟨n,z⟩),fun z => bad (.inr ⟨n,z⟩)⟩
  apply u
  intro j
  let m := plus j (S i)
  refine ⟨_,(b _ _).mpr ⟨i,lo_tab _ _,_,a,?_⟩,own x (extent c m)⟩
  exact restricted (refl _) (agreeCyl (sample_mem _))

end RR.Internal.Rounding
