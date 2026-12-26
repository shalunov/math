import Inputs922
import IU921TypicalConstantSelection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (Projection fieldRead unflat flat_unflat unflat_flat)
open JP491EffectiveSeparation (TreeOK projSet word)
open Filter

def raw (t : (List Bool × S) × S → Prop) (u : Unit × S × S → Prop)
    (z : List Bool × S) :=
  let a := z.2.map (left ∘ left)
  let b := z.2.map (right ∘ left)
  t ((z.1,a),b) ∧ u ((),a,z.2.map right)

def truncTest (p : List Bool × S → Prop) (z : List Bool × S) :=
  ∀ m < z.1.length + 1, p (z.1.take m,z.2.take m)

open Classical in
noncomputable def treeOf (p : List Bool × S → Prop) : JP491EffectiveSeparation.Test :=
  fun z => decide (truncTest p z)

theorem treeOf_iff (p : List Bool × S → Prop) (z : List Bool × S) :
    treeOf p z = true ↔ truncTest p z := by
  classical
  exact decide_eq_true_iff

theorem section_test {p : List Bool × S → Prop} (hp : ComputablePred p) :
    Computable (treeOf p) ∧ TreeOK (treeOf p) ∧
      ∀ x, x ∈ projSet (treeOf p) ↔ ∃ z : X, ∀ m, p (word x m,pref z m) := by
  classical
  have cp : ComputablePred (truncTest p) := by
    apply TypicalConstantSelection.cp_ball (Primrec.succ.comp
      (Primrec.list_length.comp Primrec.fst))
    exact pre hp ((Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  refine ⟨cp.decide,?_,fun x => exists_congr fun z => ?_⟩
  · intro u v _ h k hk
    simp only [treeOf_iff,truncTest] at h ⊢
    intro m hm
    rw [List.length_take,min_eq_left hk] at hm
    have l := Nat.le_of_lt_succ hm
    simpa only [List.take_take,min_eq_left l] using h m (lt_succ_of_le (l.trans hk))
  simp only [treeOf_iff,truncTest,word,List.length_map,List.length_range]
  constructor
  · intro g m
    simpa [pref,← List.map_take,List.take_range] using g m m (Nat.lt_succ_self _)
  intro g n m hm
  simpa only [pref,← List.map_take,List.take_range,min_eq_left (Nat.le_of_lt_succ hm)] using g m

def fiber (P : Set (W × X)) (a : X) := {x : JPCube.Cantor | (unflat x,a) ∈ P}

theorem fiber_test {P : Set (W × X)} {a : X}
    (hp : Projection fieldRead P) (ha : TypicalConstantSelection.Hyperarithmetic a) :
    ∃ t, Computable t ∧ TreeOK t ∧ projSet t = fiber P a := by
  obtain ⟨t,ht,et⟩ := hp
  obtain ⟨u,hu,eu⟩ := (point_cert ha).1
  have cp {f : ℕ → ℕ} (h : Primrec f) : Primrec (fun z : List Bool × S => z.2.map f) :=
    Primrec.list_map Primrec.snd (Primrec₂.mk (h.comp Primrec.snd))
  have c : ComputablePred (raw t u) :=
    conj (pre ht ((Primrec.fst.pair (cp (pl.comp pl))).pair (cp (pr.comp pl))))
      (pre hu ((Primrec.const ()).pair ((cp (pl.comp pl)).pair (cp pr))))
  obtain ⟨hc,hk,he⟩ := section_test c
  refine ⟨_,hc,hk,?_⟩
  ext x
  rw [he]
  have e (y : X) : (unflat x,y) ∈ P ↔
      ∃ z : X, ∀ m, t ((word x m,pref y m),pref z m) := by
    simpa only [fieldRead,flat_unflat,TypicalConstantSelection.pref,pref,word] using et (unflat x,y)
  have k (w : X) (m : ℕ) :
      raw t u (word x m,pref w m) ↔
      t ((word x m,pref ((left ∘ left) ∘ w) m),pref ((right ∘ left) ∘ w) m) ∧
        u ((),pref ((left ∘ left) ∘ w) m,pref (right ∘ w) m) := by
    simp only [raw,pref,List.map_map]
  constructor
  · rintro ⟨w,hw⟩
    have eq := (eu ((left ∘ left) ∘ w) ()).mpr
      ⟨right ∘ w,fun m => ((k w m).mp (hw m)).2⟩
    change (unflat x,a) ∈ P
    rw [eq]
    exact (e _).mpr ⟨_,fun m => ((k w m).mp (hw m)).1⟩
  intro hx
  obtain ⟨z,hz⟩ := (e a).mp hx
  obtain ⟨v,hv⟩ := (eu a ()).mp rfl
  let w := mix a z v
  have l : (left ∘ left) ∘ w = a := fst_mix _ _ _
  have r : (right ∘ left) ∘ w = z := snd_mix _ _ _
  have b : right ∘ w = v := wit_mix _ _ _
  exact ⟨w,fun m => (k w m).mpr (by rw [l,r,b]; exact ⟨hz m,hv m⟩)⟩

theorem fiber_delta {P : Set (W × X)} {a : X}
    (hp : TypicalConstantSelection.LightfaceDelta11 P)
    (ha : TypicalConstantSelection.Hyperarithmetic a) :
    JPCube.LightfaceDelta11 (fiber P a) := by
  obtain ⟨t,ht,kt,et⟩ := fiber_test hp.1 ha
  obtain ⟨s,hs,ks,es⟩ := fiber_test hp.2 ha
  exact ⟨t,s,ht,hs,kt,ks,et,es⟩

def CompactPoint : Prop :=
  ∀ P : Set (W × X), TypicalConstantSelection.LightfaceDelta11 P →
    TypicalConstantSelection.FieldInvariant TypicalConstantSelection.F P →
    (∀ w : W, IsSigmaCompact (Prod.mk w ⁻¹' P)) →
    (∀ w : W, (Prod.mk w ⁻¹' P).Nonempty) →
    ∃ a : X, (∀ᶠ w in residual W, (w,a) ∈ P) ∧ TypicalConstantSelection.Hyperarithmetic a

theorem typical_mask {P : Set (W × X)}
    (hp : TypicalConstantSelection.LightfaceDelta11 P)
    (hi : TypicalConstantSelection.FieldInvariant TypicalConstantSelection.F P)
    {a : X} (ha : TypicalConstantSelection.Hyperarithmetic a)
    (hg : ∀ᶠ w in residual W, (w,a) ∈ P) :
    ∃ q : Q, Condition q ∧ JPCube.Hyperarithmetic (mask q) ∧
      (∃ n, GraphCode n (tags q)) ∧ ∀ w ∈ D q, (w,a) ∈ P := by
  have hm : fiber P a ∈ residual JPCube.Cantor := by
    rw [← TypicalConstantSelection.tapes.residual_map_eq,Filter.mem_map]
    exact hg.mono fun w hw => by
      change (unflat (TypicalConstantSelection.flat w),a) ∈ P
      rwa [unflat_flat]
  obtain ⟨q,hq,hh,hc⟩ := free_mask (fiber_delta hp ha)
    (.inl (not_isMeagre_of_mem_residual hm))
  obtain ⟨_,_,hcode⟩ := mask_indices hh
  refine ⟨q,hq,hh,⟨_,hcode⟩,fun w hw => ?_⟩
  obtain ⟨v,hv,h⟩ := saturation.mp hw
  change a ∈ Prod.mk w ⁻¹' P
  rw [hi w v ((F_window _ _).mp h)]
  have eq : (unflat (TypicalConstantSelection.flat v),a) ∈ P := hc v hv
  rwa [unflat_flat] at eq

theorem labelled_compact_mask {P : Set (W × X)}
    (hp : TypicalConstantSelection.LightfaceDelta11 P)
    (hi : TypicalConstantSelection.FieldInvariant TypicalConstantSelection.F P)
    (hk : ∀ w : W, IsSigmaCompact (Prod.mk w ⁻¹' P))
    (hn : ∀ w : W, (Prod.mk w ⁻¹' P).Nonempty)
    (hl : TypicalConstantSelection.Labels P) :
    ∃ a : X, delta (fun _ y => a = y) ∧ ∃ q : Q, Condition q ∧
      JPCube.Hyperarithmetic (mask q) ∧ (∃ n, GraphCode n (tags q)) ∧
      ∀ w ∈ D q, (w,a) ∈ P := by
  obtain ⟨a,hg,ha⟩ := (TypicalConstantSelection.selection_of_labels P hi hk hn hl).2.2
  exact ⟨a,point_delta (ha hp),typical_mask hp hi (ha hp) hg⟩

end IU922
