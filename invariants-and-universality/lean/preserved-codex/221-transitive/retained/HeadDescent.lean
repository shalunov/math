import HeadTypical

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

variable {I : Type} {A : SortM Z I} {S : Setoid (R M)}
  {hS : Internal Z S} {B : SortM Z β} {T : SortM Z γ}

theorem finite_code {ι : Type} (F : Finset ι) (b : ι → U) (h : ∀ i, b i ∈ M)
    (Z : TransitiveZF M) : ZFSet.range (fun i : ↥F => b i.val) ∈ M := by
  induction F using Finset.induction_on with
  | empty =>
    have eq : ZFSet.range (fun i : ↥(∅ : Finset ι) => b i.val) = ∅ := by
      ext u
      simp
    rw [eq]
    exact Z.empty
  | @insert i F _ ih =>
    have eq : ZFSet.range (fun j : ↥(insert i F) => b j.val) =
        insert (b i) (ZFSet.range fun j : ↥F => b j.val) := by
      ext u
      rw [ZFSet.mem_insert_iff,ZFSet.mem_range,ZFSet.mem_range]
      constructor
      · rintro ⟨⟨j,hj⟩,rfl⟩
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact .inl rfl
        · exact .inr ⟨⟨j,hj⟩,rfl⟩
      · rintro (rfl|⟨j,rfl⟩)
        · exact ⟨⟨i,Finset.mem_insert_self i F⟩,rfl⟩
        · exact ⟨⟨j.val,Finset.mem_insert_of_mem j.property⟩,rfl⟩
    rw [eq]
    exact Z.insert (h i) ih

def subIndex (A : SortM Z I) (F : Finset I) : SortM Z ↥F where
  c i := A.c i.val
  set := ZFSet.range fun i : ↥F => A.c i.val
  ok := finite_code F A.c A.toBox.mem Z
  spec _ := ZFSet.mem_range
  inj _ _ h := Subtype.ext (A.inj h)

def keep (F : Finset I) (x : Inputs A) : Inputs (subIndex A F) where
  fn i := x i.val
  coded := x.coded.comp (r:=Subtype.val) (V.self (subIndex A F).toBox)

theorem codedKeep (A : SortM Z I) (F : Finset I) :
    V (maps A (degrees Z)).toBox (fun x =>
      (maps (subIndex A F) (degrees Z)).c (keep F x)) := by
  apply curryM (f:=keep F)
  let P := (maps A (degrees Z)).toBox
  let J := (subIndex A F).toBox
  exact evalM (A:=A) (B:=degrees Z) (T:=P.prod J) (f:=Prod.fst)
    (x:=fun p => p.2.val) (V.fst P J) (V.snd P J)

/-- Build the graph in M by bounded quantification. Unseen inputs get y₀. -/
theorem graphDescent {X : SortM Z α} {p : α → Prop} (hp : D X.toBox p)
    {u : α → β} {v : α → γ} (hu : V X.toBox (fun x => B.c (u x)))
    (hv : V X.toBox (fun x => T.c (v x))) (y₀ : γ)
    (unique : ∀ x x', p x → p x' → u x = u x' → v x = v x') :
    ∃ g : MapM B T, ∀ x, p x → v x = g (u x) := by
  let hits (b : β) (x : α) := p x ∧ B.c b = B.c (u x)
  let g (b : β) := if z : ∃ x, hits b x then v z.choose else y₀
  have good (x : α) (hx : p x) : v x = g (u x) := by
    have ex : ∃ y, hits (u x) y := ⟨x,hx,rfl⟩
    rw [show g (u x) = v ex.choose by simp only [g,dite_eq_left ex]]
    exact unique _ _ hx ex.choose_spec.1 (B.inj ex.choose_spec.2)
  let BT := B.toBox.prod T.toBox
  have hx := V.snd BT X.toBox
  have hb := (V.fst B.toBox T.toBox).up X.toBox
  have ht := (V.snd B.toBox T.toBox).up X.toBox
  have seen := (hp.comp (r:=Prod.snd) hx).and (hb.eq (hu.comp (r:=Prod.snd) hx))
  have found := D.some X.toBox (seen.and (ht.eq (hv.comp (r:=Prod.snd) hx)))
  have miss := (D.some X.toBox seen).not.and
    ((V.snd B.toBox T.toBox).eq (V.const (T.toBox.mem y₀)))
  refine ⟨⟨g,V.of_def (r:=g) T.toBox ?_⟩,good⟩
  apply (found.or miss).congr
  rintro ⟨b,t⟩
  change ((∃ x, hits b x ∧ T.c t = T.c (v x)) ∨
    (¬∃ x, hits b x) ∧ T.c t = T.c y₀) ↔ T.c t = T.c (g b)
  by_cases ex : ∃ x, hits b x
  · constructor
    · rintro (⟨x,h,e⟩|⟨h,_⟩)
      · rw [B.inj h.2,← good x h.1]
        exact e
      · exact (h ex).elim
    · intro e
      exact .inl ⟨ex.choose,ex.choose_spec,by simpa only [g,dite_eq_left ex] using e⟩
  · simp only [g,dite_eq_right ex]
    exact ⟨fun h => h.elim (fun ⟨x,hx,_⟩ => (ex ⟨x,hx⟩).elim) And.right,
      fun h => .inr ⟨ex,h⟩⟩

abbrev Output (A : SortM Z I) (hS : Internal Z S) :=
  MapM (maps A (degrees Z)) (classes hS)

/-- Both the retained set of indices and the entire graph of the answer are in M. -/
def Head (e : Numbering A) (a : Samples A) (f : Output A hS) (m : Mode) :=
  ∃ (F : Finset I) (g : Output (subIndex A F) hS),
    Typically e m fun r => f (draw a r) = g (keep F (draw a r))

/-- An externally found factor on the internal arrays needs no graph assumption.
Its exceptional set must have a code in M. -/
theorem reflectHead (e : Numbering A) (a : Samples A) (f : Output A hS)
    (m : Mode) (F : Finset I) (w : Cover M) (hw : Valid e m w)
    (h : ∀ r s : Samples A, Good e m w (arr r) → Good e m w (arr s) →
      (∀ i ∈ F, actualDegree (MissingMass.join ((a i).val, (r i).val)) =
        actualDegree (MissingMass.join ((a i).val, (s i).val))) →
      ∃ t : R M, IU1082.real t.val ∈ cell S (f (draw a r)) ∧
        IU1082.real t.val ∈ cell S (f (draw a s))) :
    Head e a f m := by
  have hd := codedDraw a
  have hu := (codedKeep A F).comp (r:=draw a) hd
  have hv := f.coded.comp (r:=draw a) hd
  refine ⟨F,?_⟩
  obtain ⟨g,hg⟩ := graphDescent (X:=maps A (reals Z)) (B:=maps (subIndex A F) (degrees Z))
    (T:=classes hS) (codedGood e m w) (u:=fun r => keep F (draw a r))
    (v:=fun r => f (draw a r)) hu hv (f (draw a a)) (by
      intro r s hr hs he
      obtain ⟨t,tr,ts⟩ := h r s hr hs fun i hi =>
        congrArg (fun z : Inputs (subIndex A F) => original (z ⟨i,hi⟩)) he
      exact ((cell_iff t).mp tr).symm.trans ((cell_iff t).mp ts))
  exact ⟨g,w,hw,hg⟩

/-- All finite index sets, including the empty set, with no AD hypothesis. -/
theorem finiteHead [Finite I] (e : Numbering A) (a : Samples A) (f : Output A hS)
    (m : Mode) : Head e a f m := by
  let := Fintype.ofFinite I
  obtain ⟨w,hw,_⟩ := always a e m (p:=fun _ => True) (fun _ => trivial)
  apply reflectHead e a f m Finset.univ w hw
  intro r s _ _ h
  have eq : draw a r = draw a s := map_ext fun i => original_inj (h i (Finset.mem_univ i))
  rw [eq]
  obtain ⟨t,ht⟩ := Quotient.mk_surjective (f (draw a s))
  exact ⟨t,(cell_iff t).mpr ht,(cell_iff t).mpr ht⟩

theorem finite_both [Finite I] (e : Numbering A) (a : Samples A) (f : Output A hS) :
    Head e a f .fair ∧ Head e a f .category :=
  ⟨finiteHead e a f .fair,finiteHead e a f .category⟩

end InternalRHead
