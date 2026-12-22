module

public import ClosedVertexFiltration
public import SmallCoverEndpoints

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper

open IU.Root

/-- Represent bounded cardinal labels without raising the vertex universe. -/
def DegreeCode (κ : Cardinal.{u}) :=
  {i : κ.ord.ToType // (Ordinal.ToType.toOrd i).val.card.ord = (Ordinal.ToType.toOrd i).val}

noncomputable def DegreeCode.value {κ : Cardinal.{u}} (d : DegreeCode κ) : Cardinal.{u} :=
  (Ordinal.ToType.toOrd d.val).val.card

theorem DegreeCode.value_lt {κ : Cardinal.{u}} (d : DegreeCode κ) : d.value < κ :=
  Cardinal.lt_ord.mp (Ordinal.ToType.toOrd d.val).property

theorem DegreeCode.value_injective {κ : Cardinal.{u}} :
    Function.Injective (DegreeCode.value (κ := κ)) := by
  intro x y h
  apply Subtype.ext
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  change (Ordinal.ToType.toOrd x.val).val = (Ordinal.ToType.toOrd y.val).val
  rw [← x.property,← y.property]
  exact congrArg Cardinal.ord h

noncomputable def DegreeCode.encode (κ d : Cardinal.{u}) (h : d < κ) : DegreeCode κ :=
  ⟨Ordinal.ToType.mk ⟨d.ord,Cardinal.ord_lt_ord.mpr h⟩,by
    rw [show Ordinal.ToType.toOrd (Ordinal.ToType.mk ⟨d.ord,Cardinal.ord_lt_ord.mpr h⟩)
      = ⟨d.ord,Cardinal.ord_lt_ord.mpr h⟩ from Ordinal.ToType.mk.symm_apply_apply _]
    exact congrArg Cardinal.ord (Cardinal.card_ord d)⟩

@[simp] theorem DegreeCode.value_encode (κ d : Cardinal.{u}) (h : d < κ) :
    (DegreeCode.encode κ d h).value = d := by
  unfold DegreeCode.value DegreeCode.encode
  rw [show Ordinal.ToType.toOrd (Ordinal.ToType.mk ⟨d.ord,Cardinal.ord_lt_ord.mpr h⟩)
    = ⟨d.ord,Cardinal.ord_lt_ord.mpr h⟩ from Ordinal.ToType.mk.symm_apply_apply _]
  exact Cardinal.card_ord d

/-- The literal successor scales k≤b<κ, represented in Type u. -/
def SuccessorEntry (κ k : Cardinal.{u}) :=
  {i : DegreeCode κ // k ≤ i.value ∧ i.value ∈ Set.range (Order.succ : Cardinal.{u} → Cardinal.{u})}

noncomputable def entryScale {κ k : Cardinal.{u}} (i : SuccessorEntry κ k) : Cardinal.{u} :=
  i.val.value

theorem entryScale_injective {κ k : Cardinal.{u}} :
    Function.Injective (entryScale (κ := κ) (k := k)) :=
  fun _ _ h => Subtype.ext (DegreeCode.value_injective h)

theorem entryScale_range (κ k : Cardinal.{u}) :
    Set.range (entryScale (κ := κ) (k := k)) =
      {b | k ≤ b ∧ b < κ ∧ b ∈ Set.range (Order.succ : Cardinal.{u} → Cardinal.{u})} := by
  ext b
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.property.1,i.val.value_lt,i.property.2⟩
  · rintro ⟨hkb,hbκ,hb⟩
    let d := DegreeCode.encode κ b hbκ
    have hd : d.value = b := DegreeCode.value_encode κ b hbκ
    exact ⟨⟨d,hd.symm ▸ ⟨hkb,hb⟩⟩,hd⟩

variable {κ k : Cardinal.{u}} {V I : Type u} {G : SimpleGraph V}

/-- The actual entry computed from finite closure, as a successor index. -/
noncomputable def entryOf (E : GraphEnumeration G κ)
    (hκ : Order.IsSuccLimit κ) (hk : k < κ) (hk0 : ℵ₀ ≤ k)
    {p : Cardinal.{u}} (hkp : k = Order.succ p) (x : V) : SuccessorEntry κ k := by
  let d := DegreeCode.encode κ (firstEntry E k x) (firstEntry_lt E hκ hk x)
  have he : d.value = firstEntry E k x :=
    DegreeCode.value_encode κ (firstEntry E k x) (firstEntry_lt E hκ hk x)
  exact ⟨d,he.symm ▸ ⟨(firstEntry_spec E hk.le x).1,firstEntry_mem_range_succ E hk0 hk hkp x⟩⟩

@[simp] theorem entryScale_entryOf (E : GraphEnumeration G κ)
    (hκ : Order.IsSuccLimit κ) (hk : k < κ) (hk0 : ℵ₀ ≤ k)
    {p : Cardinal.{u}} (hkp : k = Order.succ p) (x : V) :
    entryScale (entryOf E hκ hk hk0 hkp x) = firstEntry E k x := by
  unfold entryScale entryOf
  exact DegreeCode.value_encode κ (firstEntry E k x) (firstEntry_lt E hκ hk x)

/-- A pool of actual (not assumed surjective) injections for every earlier
coordinate, with exact range coverage and an explicit upper cardinal budget. -/
structure AddressPools {I : Type u} (b : I → Cardinal.{u}) where
  Choice : ∀ a c : I, b a < b c → Type u
  inject : ∀ a c h, Choice a c h → (b a).ord.ToType ↪ (b c).ord.ToType
  covers : ∀ a c h (s : SmallSubset (b c).ord.ToType (b a)),
    ∃ e : Choice a c h, s.val ⊆ Set.range (inject a c h e)

noncomputable def addressPoolsOfSmallCovers (b q : I → Cardinal.{u})
    (hω : ∀ a, ℵ₀ ≤ b a)
    (h : ∀ a c, b a < b c → HasSmallCover (b c).ord.ToType (b a) (q c)) :
    {P : AddressPools b // ∀ a c h, Cardinal.mk (P.Choice a c h) ≤ q c} := by
  classical
  have H (a c : I) (ha : b a < b c) := small_cover_range_injections (hω a)
    ((ha.le).trans_eq (Cardinal.mk_ord_toType (b c)).symm) (h a c ha)
  choose J e hJ he using H
  exact ⟨⟨J,e,he⟩,hJ⟩

variable {b : I → Cardinal.{u}}

structure VertexName (P : AddressPools b) (κ : Cardinal.{u}) (c : I) where
  localIndex : (b c).ord.ToType
  label : DegreeCode κ
  past : ∀ a (h : b a < b c), P.Choice a c h
  future : ∀ t, b c < b t → b t ≤ label.value → (b c).ord.ToType

abbrev AddressSpace (P : AddressPools b) (κ : Cardinal.{u}) :=
  Σ c, VertexName P κ c

variable (P : AddressPools b) (U : ∀ i, SimpleGraph (b i).ord.ToType)

def sameEntryAdj (x y : AddressSpace P κ) : Prop :=
  ∃ h : x.1 = y.1, (U y.1).Adj (h ▸ x.2.localIndex) y.2.localIndex

def earlierAdj (x y : AddressSpace P κ) : Prop :=
  ∃ (h : b x.1 < b y.1) (hd : b y.1 ≤ x.2.label.value),
    (U y.1).Adj (P.inject x.1 y.1 h (y.2.past x.1 h) (x.2.future y.1 h hd)) y.2.localIndex

/-- The printed graph of names: same-entry adjacency or exactly the later
coordinate's readout, guarded by the earlier endpoint's stored degree. -/
def nameGraph (κ : Cardinal.{u}) : SimpleGraph (AddressSpace P κ) where
  Adj x y := sameEntryAdj P U x y ∨ earlierAdj P U x y ∨ earlierAdj P U y x
  symm.symm := by
    rintro x y (⟨h,ha⟩ | he | hr)
    · left
      cases x with | mk a x =>
      cases y with | mk b y =>
      change a = b at h
      subst b
      exact ⟨rfl,(U a).symm.symm _ _ ha⟩
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inl hr)
  loopless.irrefl := by
    rintro x (⟨h,ha⟩ | ⟨h,_,_⟩ | ⟨h,_,_⟩)
    · exact (U x.1).loopless.irrefl _ ha
    · exact (lt_irrefl _ h)
    · exact (lt_irrefl _ h)

/-- Data read directly from the filtration and the separate ordinary
embeddings into U_b. In particular, this record is not an upper-bound
hypothesis about degrees in the name graph. -/
structure ReadbackInput (G : SimpleGraph V) (κ : Cardinal.{u}) {I : Type u}
    (b : I → Cardinal.{u}) (U : ∀ i, SimpleGraph (b i).ord.ToType) where
  layer : I → Set V
  layer_mono : ∀ {a c}, b a ≤ b c → layer a ⊆ layer c
  layer_size : ∀ i, Cardinal.mk (layer i) ≤ b i
  entry : V → I
  entry_mem : ∀ x, x ∈ layer (entry x)
  degree_lt : ∀ x, valency G x < κ
  forward_cap : ∀ {x y}, G.Adj x y → b (entry x) < b (entry y) → b (entry y) ≤ valency G x
  coord : ∀ i, G.induce (layer i) ↪g U i

/-- Build the readback interface from the proved closure, not an assumed
filtration or an assumed earlier degree condition. -/
noncomputable def filtrationReadbackInput
    (G : SimpleGraph V) (κ k p : Cardinal.{u}) (hκ : κ.IsSingular)
    (hk : k < κ) (hk0 : ℵ₀ ≤ k) (hkp : k = Order.succ p)
    (hV : Cardinal.mk V ≤ κ) (hd : ∀ x, valency G x < κ)
    (U : ∀ i : SuccessorEntry κ k, SimpleGraph (entryScale i).ord.ToType)
    (coord : ∀ i, G.induce (filteredLevel (graphEnumeration G κ hV) (entryScale i)) ↪g U i) :
    ReadbackInput G κ entryScale U where
  layer i := filteredLevel (graphEnumeration G κ hV) (entryScale i)
  layer_mono h := filteredLevel_mono _ h
  layer_size i := mk_filteredLevel_le _ (hk0.trans i.property.1)
  entry x := entryOf (graphEnumeration G κ hV) hκ.isSuccLimit hk hk0 hkp x
  entry_mem x := by
    rw [entryScale_entryOf]
    exact (firstEntry_spec _ hk.le x).2
  degree_lt := hd
  forward_cap := by
    intro x y hxy h
    simp only [entryScale_entryOf] at h ⊢
    exact firstEntry_edge_bound _ hk0 hk hkp hxy h
  coord := coord

namespace ReadbackInput

variable {U} (F : ReadbackInput G κ b U)

/-- x read inside the later ordinary coordinate. -/
def atCoordinate (x : V) (i : I) (h : b (F.entry x) ≤ b i) : (b i).ord.ToType :=
  F.coord i ⟨x,F.layer_mono h (F.entry_mem x)⟩

def earlierImage (a c : I) (h : b a < b c) :
    SmallSubset (b c).ord.ToType (b a) :=
  ⟨Set.range (fun x : F.layer a => F.coord c ⟨x.val,F.layer_mono h.le x.property⟩),
    Cardinal.mk_range_le.trans (F.layer_size a)⟩

noncomputable def pastChoice (a c : I) (h : b a < b c) : P.Choice a c h :=
  Classical.choose (P.covers a c h (F.earlierImage a c h))

theorem atCoordinate_in_range (x : V) (c : I) (h : b (F.entry x) < b c) :
    F.atCoordinate x c h.le ∈ Set.range (P.inject (F.entry x) c h (F.pastChoice P (F.entry x) c h)) :=
  (Classical.choose_spec (P.covers (F.entry x) c h (F.earlierImage (F.entry x) c h)))
    ⟨⟨x,F.entry_mem x⟩,rfl⟩

noncomputable def nameOf (x : V) : AddressSpace P κ :=
  ⟨F.entry x,⟨F.atCoordinate x (F.entry x) le_rfl,
    DegreeCode.encode κ (valency G x) (F.degree_lt x),
    fun a h => F.pastChoice P a (F.entry x) h,
    fun c h _ => Classical.choose (F.atCoordinate_in_range P x c h)⟩⟩

@[simp] theorem nameOf_label (x : V) : (F.nameOf P x).2.label.value = valency G x :=
  DegreeCode.value_encode κ (valency G x) (F.degree_lt x)

theorem nameOf_entry (x : V) : (F.nameOf P x).1 = F.entry x := rfl

private theorem transport_coord (x : V) {i j : I} (hi : b (F.entry x) ≤ b i)
    (h : i = j) (hj : b (F.entry x) ≤ b j) :
    (h ▸ F.atCoordinate x i hi) = F.atCoordinate x j hj := by
  subst j
  rfl

private theorem coord_adj (x y : V) (c : I)
    (hx : b (F.entry x) ≤ b c) (hy : b (F.entry y) ≤ b c) :
    (U c).Adj (F.atCoordinate x c hx) (F.atCoordinate y c hy) ↔ G.Adj x y :=
  (F.coord c).map_adj_iff

theorem sameEntry_nameOf {x y : V} (h : F.entry x = F.entry y) :
    sameEntryAdj P U (F.nameOf P x) (F.nameOf P y) ↔ G.Adj x y := by
  have ha :
      (U (F.entry y)).Adj (h ▸ F.atCoordinate x (F.entry x) le_rfl)
        (F.atCoordinate y (F.entry y) le_rfl) ↔ G.Adj x y := by
    have hh : b (F.entry x) ≤ b (F.entry y) := (congrArg b h).le
    have eq : (h ▸ F.atCoordinate x (F.entry x) le_rfl) = F.atCoordinate x (F.entry y) hh  := F.transport_coord x le_rfl h hh
    rw [eq]
    exact F.coord_adj x y _ hh le_rfl
  exact ⟨fun ⟨_,he⟩ => ha.mp he,fun hg => ⟨h,ha.mpr hg⟩⟩

theorem earlier_nameOf {x y : V} (h : b (F.entry x) < b (F.entry y)) :
    earlierAdj P U (F.nameOf P x) (F.nameOf P y) ↔ G.Adj x y := by
  have hread :
      P.inject (F.entry x) (F.entry y) h (F.pastChoice P (F.entry x) (F.entry y) h)
        (Classical.choose (F.atCoordinate_in_range P x (F.entry y) h)) =
          F.atCoordinate x (F.entry y) h.le :=
    Classical.choose_spec (F.atCoordinate_in_range P x (F.entry y) h)
  have hr :
      (U (F.entry y)).Adj
        (P.inject (F.entry x) (F.entry y) h (F.pastChoice P (F.entry x) (F.entry y) h)
          (Classical.choose (F.atCoordinate_in_range P x (F.entry y) h)))
        (F.atCoordinate y (F.entry y) le_rfl) ↔ G.Adj x y := by
    rw [hread]
    exact F.coord_adj x y _ h.le le_rfl
  constructor
  · rintro ⟨_,_,ha⟩
    exact hr.mp ha
  · intro ha
    refine ⟨h,?_,hr.mpr ha⟩
    exact (F.nameOf_label P x).symm ▸ F.forward_cap ha h

theorem nameOf_injective : Function.Injective (F.nameOf P) := by
  intro x y h
  have he : F.entry x = F.entry y := congrArg (fun v : AddressSpace P κ => v.1) h
  have heq : (⟨F.entry x,F.atCoordinate x (F.entry x) le_rfl⟩ : Σ i, (b i).ord.ToType) =
      ⟨F.entry y,F.atCoordinate y (F.entry y) le_rfl⟩ :=
    congrArg (fun v : AddressSpace P κ => (⟨v.1,v.2.localIndex⟩ : Σ i, (b i).ord.ToType)) h
  have aux {i j : I} {v : (b i).ord.ToType} {w : (b j).ord.ToType}
      (hij : i = j) (hvw : (⟨i,v⟩ : Σ i, (b i).ord.ToType) = ⟨j,w⟩) :
      (hij ▸ v) = w := by
    subst j
    exact Sigma.mk.inj_iff.mp hvw |>.2 |> eq_of_heq
  have hidx := aux he heq
  -- Factor the equality through F.coord of their common entry.
  have hx : b (F.entry x) ≤ b (F.entry y) := (congrArg b he).le
  have ht := F.transport_coord x le_rfl he hx
  rw [ht] at hidx
  exact congrArg Subtype.val ((F.coord (F.entry y)).injective hidx)

theorem nameOf_adj_iff (hb : Function.Injective b) (x y : V) :
    (nameGraph P U κ).Adj (F.nameOf P x) (F.nameOf P y) ↔ G.Adj x y := by
  constructor
  · rintro (hs | he | hr)
    · have hi : F.entry x = F.entry y := by obtain ⟨hi,_⟩ := hs; exact hi
      exact (F.sameEntry_nameOf P hi).mp hs
    · have hi : b (F.entry x) < b (F.entry y) := by obtain ⟨hi,_,_⟩ := he; exact hi
      exact (F.earlier_nameOf P hi).mp he
    · have hi : b (F.entry y) < b (F.entry x) := by obtain ⟨hi,_,_⟩ := hr; exact hi
      exact G.symm.symm _ _ ((F.earlier_nameOf P hi).mp hr)
  · intro hxy
    rcases lt_trichotomy (b (F.entry x)) (b (F.entry y)) with h | h | h
    · exact Or.inr (Or.inl ((F.earlier_nameOf P h).mpr hxy))
    · exact Or.inl ((F.sameEntry_nameOf P (hb h)).mpr hxy)
    · exact Or.inr (Or.inr ((F.earlier_nameOf P h).mpr (G.symm.symm _ _ hxy)))

/-- Actual induced embedding into the deterministic name graph, retaining
true degree as a stored label. No assumption or conclusion that the host
degree already equals that label. -/
noncomputable def nameEmbedding (hb : Function.Injective b) : G ↪g nameGraph P U κ where
  toFun := F.nameOf P
  inj' := F.nameOf_injective P
  map_rel_iff' := F.nameOf_adj_iff P hb _ _

end ReadbackInput

#print axioms entryScale_range
#print axioms filtrationReadbackInput
#print axioms ReadbackInput.nameEmbedding
#print axioms ReadbackInput.nameOf_label

end IU.ValencyUpper

