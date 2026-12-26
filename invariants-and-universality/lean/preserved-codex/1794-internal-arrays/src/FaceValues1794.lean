import FaceNames1794

/-! Pointwise comparison with the original collapsed predicates, including
the same decoder and assignment at all points of the product. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Full
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable [Nontrivial I] (X : I → Type u) (κ : Cardinal.{u})

def run (D A F : Name B) : B :=
  ⨅ x : Tuple X, allNameSome (inputs B I κ) fun t => allNameSome (Cantor B) fun y =>
    mem (pair (keyName B (coord X x)) y) A ⊓
    ((⨅ i : I, allNameSome (ord B κ) fun v => mem (pair (keyName B (tag X x i)) v) F ⊓
      mem (pair (keyName B i) v) t) ⊓ mem (pair t y) D)

def runN (G : Generic M B) (D A F : Name B) :=
  ∀ x : Tuple X, Has M x → someN G (inputs B I κ) fun t => someN G (Cantor B) fun y =>
    In G (pair (keyName B (coord X x)) y) A ∧
    (∀ i : I, Has M i → someN G (ord B κ) fun v => In G (pair (keyName B (tag X x i)) v) F ∧
      In G (pair (keyName B i) v) t) ∧ In G (pair t y) D

theorem runT (D A F : Name B) : Truth (run X κ D A F) (fun _ G => runN X κ G D A F) :=
  Truth.allS fun _ => exT _ fun _ => exT _ fun _ => (Truth.atom _).and
    ((Truth.allS fun _ => exT _ fun _ => (Truth.atom _).and (Truth.atom _)).and (Truth.atom _))

def row (J W A : Name B) : B :=
  allNameSome J fun i => allNameSome (decoders B I κ) fun D =>
    mem (pair i D) W ⊓ allNameSome (labels B X κ) (run X κ D A)

def arrays (J : Name B) : B :=
  allNameSome (space J (decoders B I κ)) fun W => allNameAll (tables B X) (row X κ J W)

def arraysN (G : Generic M B) (J : Name B) :=
  someN G (space J (decoders B I κ)) fun W => allN G (tables B X) fun A =>
    someN G J fun i => someN G (decoders B I κ) fun D =>
      In G (pair i D) W ∧ someN G (labels B X κ) (runN X κ G D A)

theorem arraysT (J : Name B) : Truth (arrays X κ J) (fun _ G => arraysN X κ G J) :=
  exT _ fun _ => allT _ fun _ => exT _ fun _ => exT _ fun _ =>
    (Truth.atom _).and (exT _ fun _ => runT _ _ _ _ _)

def families (J : Name B) : B :=
  allNameSome (powers (decoders B I κ)) fun S => allNameSome (space J S) fun W =>
    (allNameAll S fun D => allNameSome J fun i => mem (pair i D) W) ⊓
    allNameAll (tables B X) fun A => allNameSome S fun D =>
      allNameSome (labels B X κ) (run X κ D A)

def familiesN (G : Generic M B) (J : Name B) :=
  someN G (powers (decoders B I κ)) fun S => someN G (space J S) fun W =>
    (allN G S fun D => someN G J fun i => In G (pair i D) W) ∧
    allN G (tables B X) fun A => someN G S fun D =>
      someN G (labels B X κ) (runN X κ G D A)

theorem familiesT (J : Name B) : Truth (families X κ J) (fun _ G => familiesN X κ G J) :=
  exT _ fun _ => exT _ fun _ => (allT _ fun _ => exT _ fun _ => Truth.atom _).and
    (allT _ fun _ => exT _ fun _ => exT _ fun _ => runT _ _ _ _ _)

variable {X κ} (m : Interpretation G κ θ) (d : Domains G κ X)
  {D A F J : Name B} {v a f j : SetObj.{u}}

theorem runR (hd : Ref m D v) (ha : Ref m A a) (hf : Ref m F f) :
    runN X κ G D A F ↔ d.ReadsIn m.model.founded v a f := by
  unfold runN Domains.ReadsIn
  rw [Subtype.forall]
  refine forall_congr' fun x => forall_congr' fun hx => exR m (ref m d.frame.inputOwn) fun t u ht =>
    exR m (ref m d.frame.c) fun y z hy => and_congr
      (edge m (ref m (d.site.key _ (d.point _ hx))) hy ha)
      (and_congr (forall_congr' fun i => ?_) (edge m ht hy hd))
  rw [imp_iff_right (d.frame.all i)]
  exact exR m (ref m d.frame.k) fun l _ hl => and_congr
    (edge m (ref m (d.face.key _ (d.tagKey _ hx i))) hl hf)
    (edge m (ref m (d.frame.index.key _ (d.frame.all i))) hl ht)

theorem arraysR (hj : Ref m J j) :
    arraysN X κ G J ↔ d.OrdinalUniversal m.model.founded j :=
  graphs m hj (ref m d.frame.decoderOwn) fun _ _ hw =>
    allR m (ref m d.tableOwn) fun _ _ ha => exR m hj fun _ _ hi =>
      exR m (ref m d.frame.decoderOwn) fun _ _ hd => and_congr (edge m hi hd hw)
        (exR m (ref m d.labelOwn) fun _ _ hf => runR m d hd ha hf)

theorem familiesR (hj : Ref m J j) :
    familiesN X κ G J ↔ d.FamilyIn m.model.founded j :=
  exR m (ref m (m.laws.pow _ d.frame.decoderOwn).1) fun _ _ hs =>
    graphs m hj hs fun _ _ hw => and_congr
      (allR m hs fun _ _ hd => exR m hj fun _ _ hi => edge m hi hd hw)
      (allR m (ref m d.tableOwn) fun _ _ ha => exR m hs fun _ _ hd =>
        exR m (ref m d.labelOwn) fun _ _ hf => runR m d hd ha hf)

end IU1794.Extension.Internal.Full
end
