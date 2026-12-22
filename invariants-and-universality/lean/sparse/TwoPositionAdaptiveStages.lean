module
public import TwoPositionRecordBank
public import TwoPositionFiniteIncidence
public import TwoPositionColorAmalgamation

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical

variable {I : Type u} [LinearOrder I] (S : Scales I) (L : Local S)

theorem pred_lt {i j : I} (h : S.predecessor i = some j) : j < i :=
  (S.pred_spec.mp h) ▸ S.succ_gt j

theorem succ_lt_old {i j : I} (h : j < i)
    (ho : ∀ k, S.predecessor i = some k → j < k) : S.succ j < i := by
  apply lt_of_le_of_ne
  · exact le_of_not_gt (fun hh => h.not_ge (S.succ_noBetween j i hh))
  · intro hh
    exact (lt_irrefl j) (ho j (S.pred_spec.mpr hh))

structure Guest where
  V : Type u
  G : SimpleGraph V
  enter : V → I
  size_layer : ∀ i, Cardinal.mk {x : V // enter x ≤ i} ≤ S.t i
  size_past : ∀ i, Cardinal.mk {x : V // enter x < i} ≤ σ S i
  gate : ∀ {x y}, G.Adj x y → enter x < enter y → σ S (enter y) < IU.Root.valency G x

variable (G : Guest S)
abbrev At (i : I) := {x : G.V // G.enter x ≤ i}
abbrev restr (i : I) := G.G.induce {x | G.enter x ≤ i}
abbrev d (x : G.V) := IU.Root.valency G.G x

def layerMap (i : I) : restr S G i ↪g G.G :=
  SimpleGraph.Embedding.induce _

theorem local_d_le {i : I} (x : At S G i) : IU.Root.valency (restr S G i) x ≤ d S G x.val :=
  Cardinal.mk_le_of_injective ((layerMap S G i).mapNeighborSet x).injective

theorem local_d_eq_finite {i : I} (x : At S G i) (h : d S G x.val < ℵ₀) :
    IU.Root.valency (restr S G i) x = d S G x.val := by
  apply le_antisymm (local_d_le S G x)
  let f (y : G.G.neighborSet x.val) : (restr S G i).neighborSet x :=
    ⟨⟨y.val,by
      by_contra! hh
      have hh' : i < G.enter y.val := lt_of_not_ge hh
      have hj := x.property.trans_lt hh'
      exact h.not_ge ((inf_σ S ⟨G.enter x.val,hj⟩).trans (G.gate y.property hj).le)⟩,y.property⟩
  exact Cardinal.mk_le_of_injective (f := f) (fun _ _ hh => Subtype.ext
    (congrArg (fun z : (restr S G i).neighborSet x => z.val.val) hh))

structure Phase (i : I) where
  pos : At S G i ↪ L.U
  choice : Choice S (ports S L) i
  label : ∀ x, L.label i (pos x) = d S G x.val
  new_at : ∀ x, G.enter x.val = i → pos x ∈ L.new i
  prev_at : ∀ x, S.predecessor i = some (G.enter x.val) → pos x ∈ L.prev i
  old_at : ∀ x, G.enter x.val < i →
    (∀ j, S.predecessor i = some j → G.enter x.val < j) → pos x ∈ L.older i
  adj : ∀ x y, (L.graph i).Adj (pos x) (pos y) ↔ G.G.Adj x.val y.val
  slot : ∀ (x y : At S G i) (e : G.G.Adj x.val y.val),
    d S G x.val < ℵ₀ → L.slot i (pos x) (pos y) =
      ((FiniteIncidence.Encoder.number G.G (d S G) (fun _ => le_rfl)).tag x.val ⟨y.val,e⟩).getD 0

abbrev History (i : I) := ∀ j, j < i → Phase S L G j

def own (x : G.V) : At S G (G.enter x) := ⟨x,le_rfl⟩
def afterwards (x : G.V) : At S G (S.succ (G.enter x)) := ⟨x,(S.succ_gt _).le⟩

def firstPhase (x : G.V) (st : Phase S L G (G.enter x)) :
    Prefix S (ports S L) (positions S L) (G.enter x) :=
  (st.choice,⟨st.pos (own S G x),st.new_at _ rfl⟩)

def assemble (x : G.V) (st : Phase S L G (G.enter x))
    (nx : Phase S L G (S.succ (G.enter x))) : AllRecords S L :=
  ⟨G.enter x,⟨(firstPhase S L G x st,
    ⟨nx.pos (afterwards S G x),nx.prev_at _ (S.pred_spec.mpr rfl)⟩), (st.label (own S G x)).trans (nx.label (afterwards S G x)).symm⟩⟩

theorem assemble_entry (x : G.V) (st : Phase S L G (G.enter x))
    (nx : Phase S L G (S.succ (G.enter x))) : (assemble S L G x st nx).1 = G.enter x := rfl

theorem assemble_degree (x : G.V) (st : Phase S L G (G.enter x))
    (nx : Phase S L G (S.succ (G.enter x))) :
    degree S L (assemble S L G x st nx) = d S G x :=
  st.label (own S G x)

def oldAssemble {i : I} (h : History S L G i) (x : G.V) (hx : G.enter x < i)
    (ho : ∀ j, S.predecessor i = some j → G.enter x < j) : AllRecords S L :=
  assemble S L G x (h _ hx) (h _ (succ_lt_old S hx ho))

theorem oldAssemble_injective {i : I} (h : History S L G i) {x y : G.V}
    {hx : G.enter x < i} {hy : G.enter y < i}
    {ox : ∀ j, S.predecessor i = some j → G.enter x < j}
    {oy : ∀ j, S.predecessor i = some j → G.enter y < j}
    (he : oldAssemble S L G h x hx ox = oldAssemble S L G h y hy oy) : x = y := by
  let addr (p : Σ j : {k : I // k < i}, At S G j.val) : I × L.U :=
    (p.1.val,(h _ p.1.property).pos p.2)
  have hi : Function.Injective addr := by
    rintro ⟨j,p⟩ ⟨k,q⟩ hh
    have e : j = k := Subtype.ext (congrArg Prod.fst hh)
    subst k
    have ep : (h j.val j.property).pos p = (h j.val j.property).pos q := congrArg Prod.snd hh
    have eq : p = q := (h _ j.property).pos.injective ep
    subst q
    rfl
  apply congrArg (fun p : Σ j : {k : I // k < i}, At S G j.val => p.2.val)
    (hi (show addr ⟨⟨G.enter x,hx⟩,own S G x⟩ =
      addr ⟨⟨G.enter y,hy⟩,own S G y⟩ from
      congrArg (fun r => (r.1,first S L r)) he))

def prevAssemble {i : I} (hist : History S L G i) (st : Phase S L G i)
    (x : G.V) (h : S.predecessor i = some (G.enter x)) : AllRecords S L :=
  assemble S L G x (hist _ (pred_lt S h)) ((S.pred_spec.mp h).symm ▸ st)

def preSig {i : I} (hist : History S L G i) (x : G.V)
    (h : S.predecessor i = some (G.enter x)) : Set (Bit S i) :=
  (bitAtPred S h) '' (prefixCode S (ports S L) (positions S L) (G.enter x)
    (firstPhase S L G x (hist _ (pred_lt S h))))

def bits {i : I} (hist : History S L G i) (x : At S G i) (k : Bit S i) : Prop :=
  ∃ h : S.predecessor i = some (G.enter x.val),
    S.t (G.enter x.val) < d S G x.val ∧ k ∈ preSig S L G hist x.val h

theorem bits_at_prev {i : I} (hist : History S L G i) {x : At S G i} {k : Bit S i}
    (h : S.predecessor i = some (G.enter x.val)) (hd : S.t (G.enter x.val) < d S G x.val) :
    bits S L G hist x k ↔ k ∈ preSig S L G hist x.val h := by
  constructor
  · rintro ⟨h',_,hb⟩
    exact hb
  · exact fun hb => ⟨h,hd,hb⟩

structure Extension (i : I) (hist : History S L G i) where
  phase : Phase S L G i
  older : ∀ (x : G.V) (h : G.enter x < i)
    (ho : ∀ j, S.predecessor i = some j → G.enter x < j),
    (phase.choice.1.val (oldKey S L (oldAssemble S L G hist x h ho) ⟨h,ho⟩)).map Subtype.val =
      some (phase.pos ⟨x,h.le⟩)
  prior : ∀ (x : G.V) (h : S.predecessor i = some (G.enter x)),
    S.t (G.enter x) < d S G x →
    preSig S L G hist x h = row S L phase.choice (phase.pos ⟨x,(pred_lt S h).le⟩)

def state (build : ∀ i (p : History S L G i), Extension S L G i p) : ∀ i, Phase S L G i :=
  S.inf_ord.fix (fun i rec => (build i rec).phase)

theorem state_eq (build : ∀ i (p : History S L G i), Extension S L G i p) (i : I) :
    state S L G build i = (build i (fun j _ => state S L G build j)).phase :=
  S.inf_ord.fix_eq _ _

#print axioms local_d_eq_finite
#print axioms oldAssemble_injective
#print axioms state_eq

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical
open FiniteIncidence ColorAmalgamation

inductive LyrRole : Type u
  | new | prev | old
  deriving DecidableEq

variable {I : Type u} [LinearOrder I] (S : Scales I)

def codeBudget (i : I) : Cardinal.{u} :=
  (S.predecessor i).elim (S.t i) S.t

def oldIndex (i : I) : I := (S.predecessor i).getD i

def origBudget (a : Cardinal.{u}) (i : I) : LyrRole.{u} → Cardinal.{u}
  | .new => S.t i
  | .prev => codeBudget S i
  | .old => max a (σ S (oldIndex S i))

def budget (a : Cardinal.{u}) (i : I) : Role LyrRole.{u} → Cardinal.{u} :=
  Encoder.colorCap (origBudget S a i) (S.t i) (codeBudget S i)

structure RawBank (κ a : Cardinal.{u}) where
  H : I → Colored (Role LyrRole.{u})
  universal : ∀ i, (H i).Universal κ (S.t i) (budget S a i)
  a_le : ∀ i, a ≤ S.t i

variable {κ a : Cardinal.{u}} (B : RawBank S κ a)

def rawFormat (i : I) : FiniteIncidence.Format (B.H i).graph :=
  Host.format (B.H i).graph (B.H i).label (B.H i).color (fun p => ((B.universal i).1.2.1 p).1)

abbrev Carrier := Σ i, (B.H i).verts

def rawEmb (i : I) : (B.H i).verts ↪ Carrier S B :=
  ⟨fun p => ⟨i,p⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

def decEmb (i : I) : (rawFormat S B i).Position ↪ Carrier S B :=
  (Function.Embedding.subtype _).trans (rawEmb S B i)

def decGraph (i : I) : SimpleGraph (Carrier S B) :=
  (rawFormat S B i).decoded.map (decEmb S B i)

def decLabel (i : I) (p : Carrier S B) : Cardinal.{u} :=
  if h : ∃ x, decEmb S B i x = p then (rawFormat S B i).label h.choose else 0

def decSlot (i : I) (p q : Carrier S B) : ℕ :=
  if h : ∃ x, decEmb S B i x = p then
    if k : ∃ y, decEmb S B i y = q then (rawFormat S B i).slot h.choose k.choose else 0
  else 0

theorem decLabel_apply {i : I} (p : (rawFormat S B i).Position) :
    decLabel S B i (decEmb S B i p) = (rawFormat S B i).label p := by
  unfold decLabel
  split <;> rename_i h
  · rw [(decEmb S B i).injective h.choose_spec]
  · exact (h ⟨p,rfl⟩).elim

theorem decSlot_apply {i : I} (p q : (rawFormat S B i).Position) :
    decSlot S B i (decEmb S B i p) (decEmb S B i q) = (rawFormat S B i).slot p q := by
  unfold decSlot
  split <;> rename_i h
  · split <;> rename_i k
    · rw [(decEmb S B i).injective h.choose_spec,(decEmb S B i).injective k.choose_spec]
    · exact (k ⟨q,rfl⟩).elim
  · exact (h ⟨p,rfl⟩).elim

theorem dec_valency_le (i : I) (p : Carrier S B) :
    IU.Root.valency (decGraph S B i) p ≤ decLabel S B i p := by
  by_cases h : ∃ x, decEmb S B i x = p
  · obtain ⟨x,rfl⟩ := h
    rw [decLabel_apply]
    unfold IU.Root.valency
    change Cardinal.mk (((rawFormat S B i).decoded.map (decEmb S B i)).neighborSet (decEmb S B i x)) ≤ _
    rw [SimpleGraph.neighborSet_map,Cardinal.mk_image_eq_of_injOn _ _ (decEmb S B i).injective.injOn]
    exact FiniteIncidence.Format.decoded_valency _ _
  · have he : IsEmpty ((decGraph S B i).neighborSet p) := ⟨fun q =>
      h (by obtain ⟨x,y,_,hx,_⟩ := (SimpleGraph.map_adj (decEmb S B i) _ _ _).mp q.property
            exact ⟨x,hx⟩)⟩
    rw [IU.Root.valency,Cardinal.mk_eq_zero]
    exact zero_le

theorem dec_slot_unique {i : I} {p x y : Carrier S B} (hp : decLabel S B i p < ℵ₀)
    (hx : (decGraph S B i).Adj p x) (hy : (decGraph S B i).Adj p y)
    (hs : decSlot S B i p x = decSlot S B i p y) : x = y := by
  obtain ⟨p',x',hpx,rfl,rfl⟩ := (SimpleGraph.map_adj (decEmb S B i) _ _ _).mp hx
  obtain ⟨p'',y',hpy,hpp,rfl⟩ := (SimpleGraph.map_adj (decEmb S B i) _ _ _).mp hy
  have he : p'' = p' := (decEmb S B i).injective hpp
  subst p''
  rw [decLabel_apply] at hp
  rw [decSlot_apply,decSlot_apply] at hs
  exact congrArg (decEmb S B i) (FiniteIncidence.Format.slot_unique _ hp hpx hpy hs)

def positionsWith (i : I) (c : LyrRole.{u}) : Set (Carrier S B) :=
  (decEmb S B i) '' {p | (B.H i).color p.val = Role.original c}

theorem positionsWith_le (i : I) (c : LyrRole.{u}) :
    Cardinal.mk (positionsWith S B i c) ≤ origBudget S a i c := by
  rw [positionsWith,Cardinal.mk_image_eq_of_injOn _ _ (decEmb S B i).injective.injOn]
  let f : {p : (rawFormat S B i).Position // (B.H i).color p.val = Role.original c} ↪
      {p : (B.H i).verts // (B.H i).color p = Role.original c} :=
    ⟨fun p => ⟨p.val.val,p.property⟩,fun p q h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : {p : (B.H i).verts // (B.H i).color p = Role.original c} => z.val) h))⟩
  exact (Cardinal.mk_le_of_injective f.injective).trans ((B.universal i).1.2.2 (Role.original c))

theorem posWith_disjoint (i : I) {c d : LyrRole.{u}} (h : c ≠ d) {p : Carrier S B}
    (hc : p ∈ positionsWith S B i c) (hd : p ∈ positionsWith S B i d) : False := by
  obtain ⟨x,hx,he⟩ := hc
  obtain ⟨y,hy,he'⟩ := hd
  have hh : x = y := (decEmb S B i).injective (he.trans he'.symm)
  exact h (Role.original.inj (hx.symm.trans (hh.symm ▸ hy)))

def enabledOld (i : I) : Prop := ∃ j, j < oldIndex S i
def actualOld (i : I) : Set (Carrier S B) :=
  {p | p ∈ positionsWith S B i LyrRole.old ∧ enabledOld S i}

theorem actualOld_le (i : I) : Cardinal.mk (actualOld S B i) ≤ σ S (oldIndex S i) := by
  by_cases hh : enabledOld S i
  · obtain ⟨j,hj⟩ := hh
    have hBound : a ≤ σ S (oldIndex S i) := (B.a_le j).trans (t_le_σ S hj)
    have hSub : actualOld S B i ⊆ positionsWith S B i LyrRole.old := fun _ hp => hp.1
    have hLe := (Cardinal.mk_le_mk_of_subset hSub).trans (positionsWith_le S B i LyrRole.old)
    simpa only [origBudget,max_eq_right hBound] using hLe
  · have hEmpty : IsEmpty (actualOld S B i) := ⟨fun x => hh x.property.2⟩
    rw [Cardinal.mk_eq_zero]
    exact zero_le

theorem oldIndex_le (i : I) : oldIndex S i ≤ i := by
  cases h : S.predecessor i with
  | none => simp [oldIndex,h]
  | some j => simpa [oldIndex,h] using (pred_lt S h).le

theorem sigma_mono : Monotone (σ S) := by
  intro i j hj
  exact ciSup_le' fun (k : {l // l < i}) => t_le_σ S (k.property.trans_le hj)

def actualCode (i : I) : Set (Carrier S B) :=
  (rawEmb S B i) '' {p | (B.H i).color p = Role.coding}

theorem code_card (i : I) : Cardinal.mk (actualCode S B i) ≤ codeBudget S i := by
  rw [actualCode,Cardinal.mk_image_eq_of_injOn _ _ (rawEmb S B i).injective.injOn]
  exact (B.universal i).1.2.2 Role.coding

def receiver : Local S where
  U := Carrier S B
  graph := decGraph S B
  label := decLabel S B
  slot := decSlot S B
  new := fun i => positionsWith S B i LyrRole.new
  prev := fun i => positionsWith S B i LyrRole.prev
  older := actualOld S B
  code := actualCode S B
  raw := fun i => ((B.H i).graph.map (rawEmb S B i)).Adj
  valency_le := dec_valency_le S B
  slot_unique := dec_slot_unique S B
  prev_not_new := posWith_disjoint S B _ (by decide)
  older_not_new := fun ho => posWith_disjoint S B _ (by decide) ho.1
  older_not_prev := fun ho => posWith_disjoint S B _ (by decide) ho.1
  new_cap := fun i => positionsWith_le S B i LyrRole.new
  prev_cap := by
    intro i
    have hpre : S.predecessor (S.succ i) = some i := S.pred_spec.mpr rfl
    simpa [origBudget,codeBudget,hpre] using positionsWith_le S B (S.succ i) LyrRole.prev
  older_cap := fun i => (actualOld_le S B i).trans (sigma_mono S (oldIndex_le S i))
  probe_cap := by
    intro i
    have hpre : S.predecessor (S.succ i) = some i := S.pred_spec.mpr rfl
    simpa [oldIndex,hpre] using actualOld_le S B (S.succ i)
  code_cap := fun {i j} h => by simpa [codeBudget,h] using code_card S B i

#print axioms receiver

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical
open FiniteIncidence ColorAmalgamation

variable {I : Type u} [LinearOrder I] (S : Scales I)
variable {κ a : Cardinal.{u}} (B : RawBank S κ a) (G : Guest S)

def roleAt (i : I) (x : At S G i) : LyrRole.{u} :=
  if G.enter x.val = i then .new
  else if S.predecessor i = some (G.enter x.val) then .prev else .old

theorem role_new {i : I} {x : At S G i} (h : G.enter x.val = i) :
    roleAt S G i x = LyrRole.new := by simp [roleAt,h]

theorem role_prev {i : I} {x : At S G i} (h : S.predecessor i = some (G.enter x.val)) :
    roleAt S G i x = LyrRole.prev := by
  simp [roleAt,h,(pred_lt S h).ne]

theorem role_old {i : I} {x : At S G i} (h : G.enter x.val < i)
    (ho : ∀ j, S.predecessor i = some j → G.enter x.val < j) :
    roleAt S G i x = LyrRole.old := by
  have he : S.predecessor i ≠ some (G.enter x.val) := fun hn => (lt_irrefl _) (ho _ hn)
  simp [roleAt,h.ne,he]

theorem old_role_cut {i : I} {x : At S G i} (h : roleAt S G i x = LyrRole.old) :
    G.enter x.val < oldIndex S i := by
  by_cases he : G.enter x.val = i
  · simp [roleAt,he] at h
  have hlt : G.enter x.val < i := lt_of_le_of_ne x.property he
  cases hp : S.predecessor i with
  | none => simpa [oldIndex,hp] using hlt
  | some j =>
    have hj : S.succ j = i := S.pred_spec.mp hp
    have hle : G.enter x.val ≤ j := S.succ_noBetween j _ (hj ▸ hlt)
    have hn : G.enter x.val ≠ j := by
      intro heq
      have hh : S.predecessor i = some (G.enter x.val) := hp.trans (congrArg some heq.symm)
      exact LyrRole.noConfusion ((role_prev S G hh).symm.trans h)
    simpa [oldIndex,hp] using lt_of_le_of_ne hle hn

theorem role_card (i : I) (r : LyrRole.{u}) :
    Cardinal.mk {x : At S G i // roleAt S G i x = r} ≤ origBudget S a i r := by
  cases r with
  | new => exact (Cardinal.mk_subtype_le _).trans (G.size_layer i)
  | prev =>
    cases hp : S.predecessor i with
    | none =>
      have hempty : IsEmpty {x : At S G i // roleAt S G i x = LyrRole.prev} := ⟨fun x => by
        have hx := x.property
        unfold roleAt at hx
        split at hx <;> simp [hp] at hx⟩
      rw [Cardinal.mk_eq_zero]
      exact zero_le
    | some j =>
      have fle (x : {x : At S G i // roleAt S G i x = LyrRole.prev}) : G.enter x.val.val ≤ j := by
        have hx := x.property
        by_cases he : G.enter x.val.val = i
        · simp [roleAt,he] at hx
        · have eh : j = G.enter x.val.val := by simpa [roleAt,he,hp] using hx
          exact eh.ge
      let e (x : {x : At S G i // roleAt S G i x = LyrRole.prev}) : At S G j := ⟨x.val.val,fle x⟩
      have he : Function.Injective e := fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : At S G j => z.val) h))
      have hh := (Cardinal.mk_le_of_injective he).trans (G.size_layer j)
      simpa [origBudget,codeBudget,hp] using hh
  | old =>
    let e (x : {x : At S G i // roleAt S G i x = LyrRole.old}) :
      {x : G.V // G.enter x < oldIndex S i} := ⟨x.val.val,old_role_cut S G x.property⟩
    have he : Function.Injective e := fun x y h => Subtype.ext (Subtype.ext
      (congrArg (fun z : {x : G.V // G.enter x < oldIndex S i} => z.val) h))
    exact (Cardinal.mk_le_of_injective he).trans ((G.size_past _).trans (le_max_right _ _))

theorem bit_le_code (i : I) : Cardinal.mk (Bit S i) ≤ codeBudget S i := by
  cases h : S.predecessor i with
  | none =>
    have hemp : IsEmpty (Bit S i) := ⟨fun x => by simpa [h] using x.1.property⟩
    rw [Cardinal.mk_eq_zero]
    exact zero_le
  | some j =>
    rw [bit_card S h]
    simpa [codeBudget,h] using (ν_lt_t S j).le

theorem code_le_scale (i : I) : codeBudget S i ≤ S.t i := by
  cases h : S.predecessor i with
  | none => simp [codeBudget,h]
  | some j => simpa [codeBudget,h] using (S.strict (pred_lt S h)).le

abbrev localNumbered (i : I) :
    Encoder.Numbered (restr S G i) (fun x => d S G x.val) :=
  (Encoder.number G.G (d S G) (fun _ => le_rfl)).onEmbedding (e := layerMap S G i)

def req {i : I} (past : History S (receiver S B) G i) : Colored (Role LyrRole.{u}) where
  verts := Encoder.Encoded (K := Bit S i) (restr S G i) (fun x => d S G x.val)
  graph := Encoder.graph _ _ (bits S (receiver S B) G past)
  label := Encoder.rawLabel _ _ (codeBudget S i)
  color := Encoder.colors _ _ (localNumbered S G i) (roleAt S G i)

theorem row_budget {i : I} (past : History S (receiver S B) G i) (x : At S G i) :
    Cardinal.mk {k : Bit S i // bits S (receiver S B) G past x k} ≤ d S G x.val := by
  by_cases h : ∃ k, bits S (receiver S B) G past x k
  · obtain ⟨k,hp,hd,_⟩ := h
    exact (Cardinal.mk_subtype_le _).trans ((bit_card S hp).le.trans
      ((ν_lt_t S (G.enter x.val)).trans hd).le)
  · have hemp : IsEmpty {k : Bit S i // bits S (receiver S B) G past x k} :=
      ⟨fun k => h ⟨k.val,k.property⟩⟩
    rw [Cardinal.mk_eq_zero]
    exact zero_le

theorem col_budget {i : I} (past : History S (receiver S B) G i) (k : Bit S i) :
    Cardinal.mk {x : At S G i // bits S (receiver S B) G past x k} ≤ codeBudget S i := by
  let j := k.1.val
  have hp : S.predecessor i = some j := k.1.property
  have hAt (x : {x : At S G i // bits S (receiver S B) G past x k}) : G.enter x.val.val ≤ j := by
    obtain ⟨h,_,_⟩ := x.property
    exact (Option.some.inj (h.symm.trans hp)).le
  let e (x : {x : At S G i // bits S (receiver S B) G past x k}) : At S G j := ⟨x.val.val,hAt x⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun z : At S G j => z.val) h))
  simpa [codeBudget,hp] using (Cardinal.mk_le_of_injective he).trans (G.size_layer j)

theorem req_fits {i : I} (past : History S (receiver S B) G i)
    (hκ : ℵ₀ ≤ κ) (hscale : ∀ j, S.t j < κ) (hD : ∀ x, d S G x < κ) :
    (req S B G past).Fits κ (S.t i) (budget S a i) := by
  have hK := (bit_le_code S i).trans (code_le_scale S i)
  refine ⟨Encoder.encoded_card _ _ (inf_t S i) (G.size_layer i) hK,?_,?_⟩
  · intro x
    refine ⟨Encoder.raw_bound _ _ _ _ (local_d_le S G)
      (fun v hf k hb => ?_) (fun v _ => row_budget S B G past v) (col_budget S B G past) x,?_⟩
    · obtain ⟨hp,hd,_⟩ := hb
      exact hf.not_ge ((inf_t S (G.enter v.val)).trans hd.le)
    · rcases x with (x|(x|x))
      · change (if d S G x.val < ℵ₀ then d S G x.val + d S G x.val else d S G x.val) < κ
        split <;> rename_i h
        · exact (Cardinal.add_lt_aleph0 h h).trans_le hκ
        · exact hD _
      · exact ((show (2 : Cardinal.{u}) < ℵ₀ from Cardinal.natCast_lt_aleph0 (n := 2))).trans_le hκ
      · exact (code_le_scale S i).trans_lt (hscale i)
  · exact Encoder.printed_caps _ _ _ _ (inf_t S i) (G.size_layer i) hK
      (bit_le_code S i) (role_card S (a := a) G i)

#print axioms req_fits

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical
open FiniteIncidence ColorAmalgamation

variable {I : Type u} [LinearOrder I] (S : Scales I)
variable {κ a : Cardinal.{u}} (B : RawBank S κ a) (G : Guest S)

section Step
variable {i : I} (past : History S (receiver S B) G i)
variable (e : (req S B G past).Emb (B.H i))

def realized : (rawFormat S B i).Realization (restr S G i) :=
  Encoder.realization (restr S G i) (fun x => d S G x.val) (bits S (receiver S B) G past)
    (localNumbered S G i) (roleAt S G i) (codeBudget S i)
    (B.H i).graph (B.H i).label (B.H i).color
    (fun w => ((B.universal i).1.2.1 w).1) e.graph e.label e.color
    (fun x => local_d_eq_finite S G x)

def placed : At S G i ↪ Carrier S B :=
  (realized S B G past e).pos.trans (decEmb S B i)

theorem placed_raw (x : At S G i) :
    placed S B G past e x = rawEmb S B i (e.graph (Encoder.node _ _ x)) := rfl

theorem placed_label (x : At S G i) :
    decLabel S B i (placed S B G past e x) = d S G x.val := by
  rw [show placed S B G past e x = decEmb S B i ((realized S B G past e).pos x) from rfl,
    decLabel_apply]
  exact Host.decodedLabel_eq _ _ (e.label (Encoder.node _ _ x)).symm

theorem placed_role (x : At S G i) (c : LyrRole.{u}) (h : roleAt S G i x = c) :
    placed S B G past e x ∈ positionsWith S B i c := by
  refine ⟨(realized S B G past e).pos x,?_ ,rfl⟩
  change (B.H i).color (e.graph (Encoder.node _ _ x)) = _
  exact (e.color _).trans (congrArg Role.original h)

theorem placed_adj (x y : At S G i) :
    (decGraph S B i).Adj (placed S B G past e x) (placed S B G past e y) ↔ G.G.Adj x.val y.val := by
  change ((rawFormat S B i).decoded.map (decEmb S B i)).Adj
    (decEmb S B i ((realized S B G past e).pos x))
    (decEmb S B i ((realized S B G past e).pos y)) ↔ _
  rw [SimpleGraph.map_adj_apply]
  exact FiniteIncidence.Format.true_adj_iff _ (realized S B G past e) _ _

theorem placed_slot (x y : At S G i) (h : G.G.Adj x.val y.val) (hf : d S G x.val < ℵ₀) :
    decSlot S B i (placed S B G past e x) (placed S B G past e y) =
    ((Encoder.number G.G (d S G) (fun _ => le_rfl)).tag x.val ⟨y.val,h⟩).getD 0 := by
  have hp : (rawFormat S B i).label ((realized S B G past e).pos x) < ℵ₀ := by
    have h' := placed_label S B G past e x
    rw [show placed S B G past e x = decEmb S B i ((realized S B G past e).pos x) from rfl,
      decLabel_apply] at h'
    exact h'.trans_lt hf
  change decSlot S B i (decEmb S B i ((realized S B G past e).pos x))
    (decEmb S B i ((realized S B G past e).pos y)) = _
  rw [decSlot_apply,FiniteIncidence.Format.true_slot _ (realized S B G past e) h hp]
  rfl

def markers : Bit S i ↪ (actualCode S B i) where
  toFun k := ⟨rawEmb S B i (e.graph (Encoder.bit _ _ k)), e.graph (Encoder.bit _ _ k), e.color _,rfl⟩
  inj' := by
    intro k l h
    have he : rawEmb S B i (e.graph (Encoder.bit _ _ k)) =
      rawEmb S B i (e.graph (Encoder.bit _ _ l)) := congrArg Subtype.val h
    exact Sum.inr.inj (Sum.inr.inj (e.graph.injective ((rawEmb S B i).injective he)))

theorem marker_adj (x : At S G i) (k : Bit S i) :
    (receiver S B).raw i (placed S B G past e x) (markers S B G past e k).val ↔
      bits S (receiver S B) G past x k := by
  rw [placed_raw]
  change ((B.H i).graph.map (rawEmb S B i)).Adj (rawEmb S B i (e.graph (Encoder.node _ _ x)))
    (rawEmb S B i (e.graph (Encoder.bit _ _ k))) ↔ _
  rw [SimpleGraph.map_adj_apply]
  exact e.graph.map_adj_iff.trans (Encoder.orig_raw_bits _ _ _ _ _)

abbrev OldSource := {x : G.V // G.enter x < i ∧ ∀ j, S.predecessor i = some j → G.enter x < j}

def sourceKey : OldSource S G (i := i) ↪ OlderId S i :=
  ⟨fun x => oldKey S (receiver S B) (oldAssemble S (receiver S B) G past x.val x.property.1 x.property.2)
    x.property, fun _ _ he => Subtype.ext (oldAssemble_injective S _ G past (oldKey_inj S _ he))⟩

def targetOld : OldSource S G (i := i) ↪ actualOld S B i :=
  ⟨fun x => ⟨placed S B G past e ⟨x.val,x.property.1.le⟩,
    placed_role S B G past e _ LyrRole.old (role_old S G x.property.1 x.property.2),
    ⟨G.enter x.val, old_role_cut S G (x := ⟨x.val,x.property.1.le⟩) (role_old S G x.property.1 x.property.2)⟩⟩,
   fun _ _ h => Subtype.ext (congrArg (fun v : At S G i => v.val)
     ((placed S B G past e).injective (congrArg Subtype.val h)))⟩

def along {X A C : Type u} (f : X ↪ A) (g : X ↪ C) : Pinj A C :=
  let m (a : A) := if h : ∃ x, f x = a then some (g h.choose) else none
  ⟨m,by
    intro a b c ha hb
    dsimp [m] at ha hb
    split at ha <;> split at hb <;> try contradiction
    rename_i h₁ h₂
    have eq : h₁.choose = h₂.choose := g.injective ((Option.some.inj ha).trans (Option.some.inj hb).symm)
    exact h₁.choose_spec.symm.trans (eq ▸ h₂.choose_spec)⟩

theorem along_apply {X A C : Type u} (f : X ↪ A) (g : X ↪ C) (x : X) :
    (along f g).val (f x) = some (g x) := by
  unfold along
  dsimp
  split <;> rename_i h
  · rw [f.injective h.choose_spec]
  · exact (h ⟨x,rfl⟩).elim

def stageChoice : Choice S (ports S (receiver S B)) i :=
  (along (sourceKey S B G past) (targetOld S B G past e),markers S B G past e)

def phaseOf : Phase S (receiver S B) G i where
  choice := stageChoice S B G past e
  pos := placed S B G past e
  label := placed_label S B G past e
  new_at := fun x h => placed_role S B G past e x _ (role_new S G h)
  prev_at := fun x h => placed_role S B G past e x _ (role_prev S G h)
  old_at := fun x hx ho => ⟨placed_role S B G past e x _ (role_old S G hx ho),
    ⟨G.enter x.val,old_role_cut S G (role_old S G hx ho)⟩⟩
  adj := placed_adj S B G past e
  slot := placed_slot S B G past e

def extendOf : Extension S (receiver S B) G i past where
  phase := phaseOf S B G past e
  older := by
    intro x h ho
    exact congrArg (Option.map Subtype.val) (along_apply (sourceKey S B G past)
      (targetOld S B G past e) ⟨x,h,ho⟩)
  prior := by
    intro x h hd
    apply Set.ext
    intro k
    have hb := bits_at_prev S (receiver S B) G past (x := ⟨x,(pred_lt S h).le⟩) (k := k) h hd
    have hr := marker_adj S B G past e ⟨x,(pred_lt S h).le⟩ k
    exact hb.symm.trans hr.symm

def extend (hκ : ℵ₀ ≤ κ) (hscale : ∀ j, S.t j < κ) (hD : ∀ x, d S G x < κ) :
    Extension S (receiver S B) G i past :=
  extendOf S B G past (Classical.choice ((B.universal i).2 _ (req_fits S B G past hκ hscale hD)))

#print axioms extend

end Step
end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical

variable {I : Type u} [LinearOrder I] (S : Scales I) (L : Local S) (G : Guest S)
variable (step : ∀ i (p : History S L G i), Extension S L G i p)

def placedRecord (x : G.V) : AllRecords S L :=
  assemble S L G x (state S L G step _) (state S L G step _)

theorem entry_placed (x : G.V) : (placedRecord S L G step x).1 = G.enter x := rfl

theorem first_at {i : I} {x : G.V} (h : G.enter x = i) :
    first S L (placedRecord S L G step x) =
      (state S L G step i).pos ⟨x,h.le⟩ := by cases h; rfl

theorem second_at {i : I} {x : G.V} (h : G.enter x = i) :
    second S L (placedRecord S L G step x) =
      (state S L G step (S.succ i)).pos ⟨x,((S.succ_gt (G.enter x)).le.trans_eq (congrArg S.succ h))⟩ := by
  cases h
  rfl

theorem second_prev {i : I} {x : G.V} (h : S.predecessor i = some (G.enter x)) :
    second S L (placedRecord S L G step x) =
      (state S L G step i).pos ⟨x,(pred_lt S h).le⟩ := by
  have hp : S.succ (G.enter x) = i := S.pred_spec.mp h
  cases hp
  rfl

theorem placedRecord_inj : Function.Injective (placedRecord S L G step) := by
  intro x y h
  have hj : G.enter x = G.enter y := congrArg Sigma.fst h
  have e := congrArg (first S L) h
  rw [first_at S L G step hj,first_at S L G step (x := y) rfl] at e
  exact congrArg Subtype.val ((state S L G step (G.enter y)).pos.injective e)

def itinerary : G.V ↪ AllRecords S L := ⟨placedRecord S L G step,placedRecord_inj S L G step⟩

theorem lookup_old_stage {i : I} {x : G.V} (h : G.enter x < i)
    (ho : ∀ j, S.predecessor i = some j → G.enter x < j) :
    read S L (state S L G step i).choice
      (placedRecord S L G step x) = some ((state S L G step i).pos ⟨x,h.le⟩) := by
  have hc := (step i (fun j _ => state S L G step j)).older x h ho
  rw [← state_eq S L G step i] at hc
  let r := placedRecord S L G step x
  let c := (state S L G step i).choice
  let p := (state S L G step i).pos ⟨x,h.le⟩
  have hk : (c.1.val (oldKey S L r ⟨h,ho⟩)).map Subtype.val = some p := hc
  have hn : S.predecessor i ≠ some r.1 := fun hh => (lt_irrefl _) (ho _ hh)
  unfold read
  rw [dite_eq_right hn,dite_eq_left (show r.1 < i ∧ ∀ j, S.predecessor i = some j → r.1 < j from ⟨h,ho⟩)]
  unfold fromEarlier
  cases hs : c.1.val (oldKey S L r ⟨h,ho⟩) with
  | none =>
    try rw [hs] at hk
    change (none : Option L.U) = some p at hk
    cases hk
  | some q =>
    have hq : q.val = p := by
      try rw [hs] at hk
      change some q.val = some p at hk
      exact Option.some.inj hk
    have hlabel : L.label i q.val = degree S L r := hq ▸ ((state S L G step i).label _).trans
      (assemble_degree S L G x _ _).symm
    change (if L.label i q.val = degree S L r then some q.val else none) = some p
    rw [ite_eq_left hlabel,hq]

theorem lookup_prev_complete {i : I} {x : G.V} (h : S.predecessor i = some (G.enter x))
    (hd : S.t (G.enter x) < d S G x) :
    read S L (state S L G step i).choice
      (placedRecord S L G step x) = some ((state S L G step i).pos ⟨x,(pred_lt S h).le⟩) := by
  have hc := (step i (fun j _ => state S L G step j)).prior x h hd
  rw [← state_eq S L G step i] at hc
  let r := placedRecord S L G step x
  let c := (state S L G step i).choice
  have hs : second S L r = (state S L G step i).pos ⟨x,(pred_lt S h).le⟩ := second_prev S L G step h
  have hh : prevOK S L c r h := by
    refine ⟨hd.trans_eq (assemble_degree S L G x _ _).symm,?_⟩
    rw [hs]
    exact hc
  unfold read
  rw [dite_eq_left (show S.predecessor i = some r.1 from h),ite_eq_left hh,hs]

theorem lookup_sound {i : I} {x : G.V} (ha : G.enter x < i) {p : L.U}
    (hh : read S L (state S L G step i).choice (placedRecord S L G step x) = some p) :
    p = (state S L G step i).pos ⟨x,ha.le⟩ := by
  by_cases hp : S.predecessor i = some (G.enter x)
  · have h' := hh
    unfold read at h'
    rw [dite_eq_left (show S.predecessor i = some (placedRecord S L G step x).1 from hp)] at h'
    split at h' <;> try contradiction
    exact (Option.some.inj h').symm.trans (second_prev S L G step hp)
  · have hord (j : I) (h : S.predecessor i = some j) : G.enter x < j := by
      have hh' : S.succ j = i := S.pred_spec.mp h
      have hle : G.enter x ≤ j := S.succ_noBetween j _ (hh' ▸ ha)
      exact lt_of_le_of_ne hle (fun he => hp (he.symm ▸ h))
    exact Option.some.inj (hh.symm.trans (lookup_old_stage S L G step ha hord))

theorem lookup_complete {i : I} {x : G.V} (h : G.enter x < i) (hd : σ S i < d S G x) :
    read S L (state S L G step i).choice
      (placedRecord S L G step x) = some ((state S L G step i).pos ⟨x,h.le⟩) := by
  by_cases hp : S.predecessor i = some (G.enter x)
  · have hs : S.succ (G.enter x) = i := S.pred_spec.mp hp
    exact lookup_prev_complete S L G step hp ((hs ▸ σ_succ S (G.enter x)).symm.trans_lt hd)
  · apply lookup_old_stage S L G step h
    intro j hj
    have hs : S.succ j = i := S.pred_spec.mp hj
    exact lt_of_le_of_ne (S.succ_noBetween j _ (hs ▸ h)) (fun e => hp (e.symm ▸ hj))

theorem decoder_at {i : I} {x y : G.V} (hy : G.enter y = i) :
    decoder S L i (common S L (placedRecord S L G step y)) (placedRecord S L G step x) =
    read S L (state S L G step i).choice (placedRecord S L G step x) := by
  cases hy
  unfold decoder
  rw [dite_eq_left (show (common S L (placedRecord S L G step y)).1 = G.enter y from rfl)]
  rfl

theorem common_at {i : I} {x : G.V} (h : G.enter x = i) :
    common S L (placedRecord S L G step x) = ⟨i,(state S L G step i).choice⟩ := by cases h; rfl

theorem certifiedPlacement : Placement (tables S L) G.G (itinerary S L G step) where
  degree_eq := fun x => (assemble_degree S L G x _ _).symm
  same_choice := by
    intro x y h
    change G.enter x = G.enter y at h
    exact (common_at S L G step h).trans (common_at S L G step (x := y) rfl).symm
  same_first := by
    intro x y h
    change G.enter x = G.enter y at h
    change (L.graph (G.enter x)).Adj
      (first S L (placedRecord S L G step x)) (first S L (placedRecord S L G step y)) ↔ _
    rw [first_at S L G step (x := x) rfl, first_at S L G step h.symm]
    exact (state S L G step _).adj _ _
  same_second := by
    intro x y h he
    change G.enter x = G.enter y at h
    change (L.graph (S.succ (G.enter x))).Adj
      (second S L (placedRecord S L G step x)) (second S L (placedRecord S L G step y))
    rw [second_at S L G step (x := x) rfl, second_at S L G step h.symm]
    exact ((state S L G step _).adj _ _).mpr he
  same_incidence := by
    intro x y h he hf
    change G.enter x = G.enter y at h
    change degree S L (placedRecord S L G step x) < ℵ₀ at hf
    change L.slot (G.enter x) (first S L (placedRecord S L G step x))
      (first S L (placedRecord S L G step y)) =
      L.slot (S.succ (G.enter x)) (second S L (placedRecord S L G step x))
        (second S L (placedRecord S L G step y))
    rw [first_at S L G step (x := x) rfl, first_at S L G step h.symm,
      second_at S L G step (x := x) rfl, second_at S L G step h.symm]
    have hf' := (assemble_degree S L G x _ _).symm.trans_lt hf
    let j := G.enter x
    let sx : At S G (S.succ j) := ⟨x,(S.succ_gt j).le⟩
    let sy : At S G (S.succ j) := ⟨y,h ▸ (S.succ_gt j).le⟩
    have h₂ := (state S L G step (S.succ j)).slot sx sy he hf'
    exact ((state S L G step j).slot ⟨x,le_rfl⟩ ⟨y,h.symm.le⟩ he hf').trans h₂.symm
  later_first_sound := by
    intro x y p h hp ha
    change G.enter x < G.enter y at h
    change decoder S L (G.enter y) (common S L (placedRecord S L G step y))
      (placedRecord S L G step x) = some p at hp
    rw [decoder_at S L G step (x := x) (y := y) rfl] at hp
    change (L.graph (G.enter y)).Adj p (first S L (placedRecord S L G step y)) at ha
    rw [lookup_sound S L G step h hp,first_at S L G step (x := y) rfl] at ha
    exact ((state S L G step _).adj _ _).mp ha
  later_first_complete := by
    intro x y h he
    change G.enter x < G.enter y at h
    refine ⟨(state S L G step (G.enter y)).pos ⟨x,h.le⟩,?_,?_⟩
    · change decoder S L (G.enter y) (common S L (placedRecord S L G step y))
        (placedRecord S L G step x) = _
      rw [decoder_at S L G step (x := x) (y := y) rfl]
      exact lookup_complete S L G step h (G.gate he h)
    · change (L.graph (G.enter y)).Adj _ (first S L (placedRecord S L G step y))
      rw [first_at S L G step (x := y) rfl]
      exact ((state S L G step _).adj _ _).mpr he
  later_active := by
    intro x y h he
    change G.enter x < G.enter y at h
    exact (G.gate he h).trans_eq (assemble_degree S L G x _ _).symm
  later_second := by
    intro x y h he
    change G.enter x < G.enter y at h
    let i := G.enter y
    let vx : At S G (S.succ i) := ⟨x,(h.trans (S.succ_gt i)).le⟩
    let vy : At S G (S.succ i) := afterwards S G y
    let f := state S L G step (S.succ i)
    refine ⟨f.pos vx,f.old_at vx (h.trans (S.succ_gt i)) ?_,?_,?_⟩
    · intro j hp
      have hh : j = i := Option.some.inj (hp.symm.trans (S.pred_spec.mpr rfl))
      exact hh.symm ▸ h
    · exact (f.label vx).trans (assemble_degree S L G x _ _).symm
    · change (L.graph (S.succ i)).Adj (f.pos vx) (f.pos vy)
      exact (f.adj vx vy).mpr he

#print axioms certifiedPlacement

end
end IU.Root.TwoPosition.RecordBank
