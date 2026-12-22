module
public import InternalSparseBlocks

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse.SplitCompletion

open SimpleGraph SimpleGraph.Walk EdgeOrientation
variable {V B : Type u} (T : System V B) (F : V → Prop)

/-- A low edge is remembered with its old piece label, even if several
host labels recorded the same endpoint pair. -/
abbrev LowEdge := { e : WitnessDecoder.EdgeSlot T // ∃ x ∈ e.2.val, F x }

abbrev Vertex := V ⊕ (B × ℕ)
abbrev Label := B ⊕ LowEdge T F

def active (b : B) : Set V := {x | ∃ y, (T.piece b).Adj x y ∧ ¬F x ∧ ¬F y}

theorem active_not_low {b : B} {x : V} (h : x ∈ active T F b) : ¬F x :=
  h.choose_spec.2.1

def coreAdj (b : B) : Vertex (V := V) (B := B) → Vertex (V := V) (B := B) → Prop
  | .inl x,.inl y => (T.piece b).Adj x y ∧ ¬F x ∧ ¬F y
  | .inl x,.inr (c,_) | .inr (c,_),.inl x => c = b ∧ x ∈ active T F b
  | .inr (c,n), .inr (d,m) => c = b ∧ d = b ∧ n ≠ m

def core (b : B) : SimpleGraph (Vertex (V := V) (B := B)) where
  Adj := coreAdj T F b
  symm.symm := by
    rintro (x|⟨c,n⟩) (y|⟨d,m⟩) h
    · exact ⟨h.1.symm,h.2.2,h.2.1⟩
    · exact h
    · exact h
    · exact ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless.irrefl := by
    rintro (x|⟨c,n⟩) h
    · exact h.1.ne rfl
    · exact h.2.2 rfl

def singleAdj (e : LowEdge T F) : Vertex (V := V) (B := B) → Vertex (V := V) (B := B) → Prop
  | .inl x,.inl y => e.val.2.val = s(x,y) ∧ x ≠ y
  | _,_ => False

def single (e : LowEdge T F) : SimpleGraph (Vertex (V := V) (B := B)) where
  Adj := singleAdj T F e
  symm.symm := by
    rintro (x|x) (y|y) h
    · exact ⟨h.1.trans Sym2.eq_swap,h.2.symm⟩
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    rintro (x|x) h
    · exact h.2 rfl
    · exact h

def splitComplete : System (Vertex (V := V) (B := B)) (Label T F) where
  members := fun t => (Sum.elim (core T F) (single T F) t).support
  piece := Sum.elim (core T F) (single T F)
  supported := fun h => ⟨⟨_,h⟩,⟨_,h.symm⟩⟩

theorem lowEdge_touches_of_adj {e : LowEdge T F} {x y : V}
    (h : (single T F e).Adj (.inl x) (.inl y)) : F x ∨ F y := by
  obtain ⟨z,hz,hF⟩ := e.property
  have he : e.val.2.val = s(x,y) := h.1
  rw [he,Sym2.mem_iff] at hz
  exact hz.elim (fun hh => .inl (hh ▸ hF)) (fun hh => .inr (hh ▸ hF))

theorem lowEdge_adj_of_split {b : B} {x y : V} (h : (T.piece b).Adj x y)
    (hF : F x ∨ F y) :
    ∃ (e : LowEdge T F), e.val.1 = b ∧ (single T F e).Adj (.inl x) (.inl y) := by
  let z : WitnessDecoder.EdgeSlot T := ⟨b,midpoint h⟩
  have hLow : ∃ w ∈ z.2.val, F w := hF.elim
    (fun hx => ⟨x,by simp [z,midpoint],hx⟩) (fun hy => ⟨y,by simp [z,midpoint],hy⟩)
  exact ⟨⟨z,hLow⟩,rfl,rfl,h.ne⟩

theorem old_adj_iff (x y : V) :
    (splitComplete T F).graph.Adj (.inl x) (.inl y) ↔ T.graph.Adj x y := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := iSup_adj.mp h
    cases b with
    | inl b => exact iSup_adj.mpr ⟨b,hb.1⟩
    | inr e =>
      have he : e.val.2.val = s(x,y) := hb.1
      have h' := e.val.2.property
      rw [he] at h'
      exact iSup_adj.mpr ⟨e.val.1,h'⟩
  · intro h
    obtain ⟨b,hb⟩ := iSup_adj.mp h
    by_cases hF : F x ∨ F y
    · obtain ⟨e,_,he⟩ := lowEdge_adj_of_split T F hb hF
      exact iSup_adj.mpr ⟨.inr e,he⟩
    · exact iSup_adj.mpr ⟨.inl b,hb,(fun hx => hF (.inl hx)),(fun hy => hF (.inr hy))⟩

def oldEmbedding : T.graph ↪g (splitComplete T F).graph where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := old_adj_iff T F _ _

/-- A fresh hub address stores an actual old degree contribution for its
piece (choose one old neighbor in the high-only piece) and its natural
coordinate. All old incidences below retain their exact old pair. -/
noncomputable def packetEncode (x : V) (p : (splitComplete T F).DegreePacket (.inl x)) :
    T.DegreePacket x ⊕ (T.DegreePacket x × ULift.{u} ℕ) := by
  rcases p with ⟨b,⟨(y|⟨d,n⟩),h⟩⟩
  · cases b with
    | inl b =>
      exact .inl ⟨b,⟨y,h.1⟩⟩
    | inr e =>
      have he : e.val.2.val = s(x,y) := h.1
      have h' := e.val.2.property
      rw [he] at h'
      exact .inl ⟨e.val.1,⟨y,h'⟩⟩
  · cases b with
    | inl b =>
      have hb : d = b ∧ x ∈ active T F b := h
      exact .inr (⟨b,⟨hb.2.choose,hb.2.choose_spec.1⟩⟩,⟨n⟩)
    | inr e => exact False.elim h


theorem lowEdge_ext {e f : LowEdge T F} (h₀ : e.val.1 = f.val.1)
    (h₁ : e.val.2.val = f.val.2.val) : e = f := by
  obtain ⟨⟨b,e⟩,he⟩ := e
  obtain ⟨⟨c,f⟩,hf⟩ := f
  change b = c at h₀
  subst c
  have h : e = f := Subtype.ext h₁
  subst f
  rfl

theorem packetEncode_injective (x : V) : Function.Injective (packetEncode T F x) := by
  rintro ⟨(b|e),⟨(y|⟨c,n⟩),h⟩⟩ ⟨(d|f),⟨(z|⟨k,m⟩),h'⟩⟩ hh
  all_goals try contradiction
  all_goals simp only [packetEncode, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq] at hh
  · have hb := congrArg Sigma.fst hh
    have hy := congrArg (fun p : T.DegreePacket x => p.2.val) hh
    change b = d at hb
    change y = z at hy
    subst d z
    rfl
  · have hy := congrArg (fun p : T.DegreePacket x => p.2.val) hh
    change y = z at hy
    subst z
    exact False.elim ((lowEdge_touches_of_adj T F h').elim h.2.1 h.2.2)
  · have hn : c = b := h.1
    have hm : k = d := h'.1
    have hb := congrArg Sigma.fst hh.1
    have hnm := congrArg ULift.down hh.2
    change b = d at hb
    change n = m at hnm
    subst c k d m
    rfl
  · have hy := congrArg (fun p : T.DegreePacket x => p.2.val) hh
    change y = z at hy
    subst z
    exact False.elim ((lowEdge_touches_of_adj T F h).elim h'.2.1 h'.2.2)
  · have hb := congrArg Sigma.fst hh
    have hy := congrArg (fun p : T.DegreePacket x => p.2.val) hh
    change y = z at hy
    subst z
    have he := lowEdge_ext T F hb (h.1.trans h'.1.symm)
    subst f
    rfl

theorem packetEncode_of_low {x : V} (hx : F x) (p : (splitComplete T F).DegreePacket (.inl x)) :
    ∃ a, packetEncode T F x p = .inl a := by
  rcases p with ⟨(b|e),⟨(y|⟨c,n⟩),h⟩⟩
  · exact (h.2.1 hx).elim
  · exact (active_not_low T F h.2 hx).elim
  · exact ⟨_,rfl⟩
  · exact h.elim

noncomputable def lowPacketToOld {x : V} (hx : F x) :
    (splitComplete T F).DegreePacket (.inl x) ↪ T.DegreePacket x where
  toFun p := (packetEncode_of_low T F hx p).choose
  inj' := by
    intro p q h
    have hp := (packetEncode_of_low T F hx p).choose_spec
    have hq := (packetEncode_of_low T F hx q).choose_spec
    apply packetEncode_injective T F x
    exact hp.trans ((congrArg Sum.inl h).trans hq.symm)

def oldPacketToLow {x : V} (hx : F x) :
    T.DegreePacket x ↪ (splitComplete T F).DegreePacket (.inl x) where
  toFun p :=
    ⟨.inr ⟨⟨p.1,midpoint p.2.property⟩,⟨x,by simp [midpoint],hx⟩⟩,⟨.inl p.2.val,rfl,p.2.property.ne⟩⟩
  inj' := by
    rintro ⟨b,⟨y,h⟩⟩ ⟨c,⟨z,h'⟩⟩ he
    have hh := congrArg Sigma.fst he
    have ht := congrArg (fun t : LowEdge T F => t.val.1) (Sum.inr.inj hh)
    have hv := congrArg (fun p : (splitComplete T F).DegreePacket (.inl x) => p.2.val) he
    change b = c at ht
    have hy : y = z := Sum.inl.inj hv
    subst c z
    rfl

theorem low_packet_eq_original {x : V} (hx : F x) :
    Cardinal.mk ((splitComplete T F).DegreePacket (.inl x)) = Cardinal.mk (T.DegreePacket x) :=
  (Cardinal.mk_le_of_injective (lowPacketToOld T F hx).injective).antisymm
    (Cardinal.mk_le_of_injective (oldPacketToLow T F hx).injective)

/-- The actual post-split-and-complete aggregate degree at an old point.
No no-finite-vertices premise: low points preserve the old packet exactly;
otherwise the new contributions cost only a countable multiple of that packet. -/
theorem old_packet_le_budget (x : V) {d : Cardinal.{u}}
    (hOld : Cardinal.mk (T.DegreePacket x) ≤ d) (hInf : ¬F x → ℵ₀ ≤ d) :
    Cardinal.mk ((splitComplete T F).DegreePacket (.inl x)) ≤ d := by
  by_cases hx : F x
  · exact (low_packet_eq_original T F hx).trans_le hOld
  · apply (Cardinal.mk_le_of_injective (packetEncode_injective T F x)).trans
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_prod,Cardinal.lift_id,
      Cardinal.lift_id,Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0]
    have hd := hInf hx
    exact (add_le_add hOld ((mul_le_mul' hOld hd).trans_eq (Cardinal.mul_eq_self hd))).trans_eq
      (Cardinal.add_eq_self hd)

#print axioms low_packet_eq_original
#print axioms old_packet_le_budget


/-- Nonseparability transports through a map into an ambient vertex type,
where points outside the image are isolated. -/
theorem nonseparable_map {U W : Type u} {K : SimpleGraph U}
    (f : U ↪ W) (h : OrdinaryBlocks.Nonseparable K) :
    OrdinaryBlocks.Nonseparable (K.map f) := by
  obtain ⟨a,b,hab⟩ := h.hasEdge
  refine ⟨⟨f a,f b,map_adj_apply.mpr hab⟩,?_,?_⟩
  · intro x y hx hy
    rw [SimpleGraph.support_map] at hx hy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    exact (h.connected hx hy).map (Embedding.map f K).toHom
  · intro x y z hx hy hxz hyz
    rw [SimpleGraph.support_map] at hx hy
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    by_cases hz : z ∈ Set.range f
    · obtain ⟨z,rfl⟩ := hz
      let mapDel : OrdinaryBlocks.restrictEdges K (· ≠ z) →g
          OrdinaryBlocks.restrictEdges (K.map f) (· ≠ f z) :=
        ⟨f,fun h => ⟨map_adj_apply.mpr h.1,f.injective.ne h.2.1,f.injective.ne h.2.2⟩⟩
      exact (h.deletion hx hy (fun he => hxz (congrArg f he)) (fun he => hyz (congrArg f he))).map mapDel
    · let mapDel : K →g OrdinaryBlocks.restrictEdges (K.map f) (· ≠ z) :=
        ⟨f,fun {i j} h => ⟨map_adj_apply.mpr h,fun he => hz ⟨i,he⟩,fun he => hz ⟨j,he⟩⟩⟩
      exact (h.connected hx hy).map mapDel

theorem all_neighbor_degree_mono {U : Type u} {K L : SimpleGraph U} (h : K ≤ L) (x : U) :
    valency K x ≤ valency L x :=
  Cardinal.mk_subtype_le_of_subset (show K.neighborSet x ⊆ L.neighborSet x from fun _ hx => h hx)

def coreIn (b : B) : (active T F b ⊕ ℕ) ↪ Vertex (V := V) (B := B) where
  toFun
    | .inl x => .inl x.val
    | .inr n => .inr (b,n)
  inj' := by
    rintro (x|m) (y|n) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj h))

theorem core_eq_map (b : B) :
    core T F b = (completePiece ((T.piece b).induce (active T F b))).map (coreIn T F b) := by
  ext p q
  rw [map_adj]
  rcases p with (x|⟨c,n⟩) <;> rcases q with (y|⟨d,m⟩)
  · constructor
    · intro h
      exact ⟨.inl ⟨x, y,h.1,h.2⟩,.inl ⟨y,x,h.1.symm,h.2.2,h.2.1⟩,h.1,rfl,rfl⟩
    · rintro ⟨(a|a),(b|b),h,ha,hb⟩ <;> try cases ha; try cases hb
      exact ⟨h,active_not_low T F a.property,active_not_low T F b.property⟩
  · constructor
    · intro h
      obtain ⟨rfl,hx⟩ := h
      exact ⟨.inl ⟨x,hx⟩,.inr m,trivial,rfl,rfl⟩
    · rintro ⟨(a|a),(e|e),_,ha,hb⟩ <;> try cases ha; try cases hb
      exact ⟨rfl,a.property⟩
  · constructor
    · intro h
      obtain ⟨rfl,hy⟩ := h
      exact ⟨.inr n,.inl ⟨y,hy⟩,trivial,rfl,rfl⟩
    · rintro ⟨(a|a),(e|e),_,ha,hb⟩ <;> try cases ha; try cases hb
      exact ⟨rfl,e.property⟩
  · constructor
    · intro h
      obtain ⟨rfl,rfl,he⟩ := h
      exact ⟨.inr n,.inr m,he,rfl,rfl⟩
    · rintro ⟨(a|a),(e|e),h,ha,hb⟩ <;> try cases ha; try cases hb
      exact ⟨rfl,rfl,h⟩

theorem core_support (b : B) : (core T F b).support = Set.range (coreIn T F b) := by
  rw [core_eq_map,SimpleGraph.support_map,completePiece_support,Set.image_univ]

theorem support_of_map_edist_le {U W : Type u} (K : SimpleGraph U) (f : U ↪ W)
    (d : ℕ∞) (h : ∀ u v : U, K.edist u v ≤ d)
    {x y : W} (hx : x ∈ (K.map f).support) (hy : y ∈ (K.map f).support) :
    (K.map f).edist x y ≤ d := by
  rw [SimpleGraph.support_map] at hx hy
  obtain ⟨x,_,rfl⟩ := hx
  obtain ⟨y,_,rfl⟩ := hy
  by_cases hp : K.edist x y = ⊤
  · exact le_top.trans (hp ▸ h x y)
  · obtain ⟨q,hq⟩ := exists_walk_of_edist_ne_top hp
    have hh := (q.map (Embedding.map f K).toHom).edist_le
    change (K.map f).edist (f x) (f y) ≤ ((q.map (Embedding.map f K).toHom).length : ℕ∞) at hh
    rw [length_map,hq] at hh
    exact hh.trans (h x y)

theorem core_diameter (b : B) {x y : Vertex (V := V) (B := B)}
    (hx : x ∈ (core T F b).support) (hy : y ∈ (core T F b).support) :
    (core T F b).edist x y ≤ 2 := by
  rw [core_eq_map] at hx hy ⊢
  exact support_of_map_edist_le _ _ 2 (completePiece_diameter _) hx hy

theorem core_nonseparable (b : B) : OrdinaryBlocks.Nonseparable (core T F b) := by
  rw [core_eq_map]
  exact nonseparable_map _ (completePiece_nonseparable _)

theorem core_support_size_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (b : B)
    (h : Cardinal.mk (T.members b) < κ) : Cardinal.mk (core T F b).support < κ := by
  rw [core_support]
  apply Cardinal.mk_range_le.trans_lt
  apply completePiece_size_lt hκ
  exact (Cardinal.mk_subtype_le_of_subset (fun _ hx => (T.supported hx.choose_spec.1).1)).trans_lt h

theorem core_infinite_min_degree (b : B) {x : Vertex (V := V) (B := B)}
    (hx : x ∈ (core T F b).support) : ℵ₀ ≤ valency (core T F b) x := by
  rw [core_support] at hx
  obtain ⟨z,rfl⟩ := hx
  rw [core_eq_map]
  exact (completePiece_infinite_min_degree _ _).trans
    (Cardinal.mk_le_of_injective ((Embedding.map _ _).mapNeighborSet z).injective)

theorem single_support_iff {e : LowEdge T F} {p : Vertex (V := V) (B := B)} :
    p ∈ (single T F e).support ↔ ∃ x ∈ e.val.2.val, p = .inl x := by
  constructor
  · rintro ⟨(y|w),h⟩
    · cases p with
      | inl x =>
        have hh : e.val.2.val = s(x,y) := h.1
        exact ⟨x,by rw [hh]; simp,rfl⟩
      | inr z => exact h.elim
    · cases p <;> exact h.elim
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hx
    have hj : (T.piece e.val.1).Adj x y := by
      have h := e.val.2.property
      rwa [hy] at h
    exact ⟨.inl y,hy,hj.ne⟩

theorem single_adj_of_support_ne {e : LowEdge T F} {p q : Vertex (V := V) (B := B)}
    (hp : p ∈ (single T F e).support) (hq : q ∈ (single T F e).support) (hn : p ≠ q) :
    (single T F e).Adj p q := by
  obtain ⟨x,hx,rfl⟩ := (single_support_iff T F).mp hp
  obtain ⟨y,hy,rfl⟩ := (single_support_iff T F).mp hq
  have he := fun h : x = y => hn (congrArg Sum.inl h)
  exact ⟨(Sym2.mem_and_mem_iff he).mp ⟨hx,hy⟩,he⟩

theorem single_has_edge (e : LowEdge T F) :
    (single T F e).Adj (.inl (left e.val.2)) (.inl (right e.val.2)) :=
  ⟨represent e.val.2,(adjacent e.val.2).ne⟩

theorem single_nonseparable (e : LowEdge T F) : OrdinaryBlocks.Nonseparable (single T F e) := by
  refine ⟨⟨_,_,single_has_edge T F e⟩,?_,?_⟩
  · intro x y hx hy
    by_cases he : x = y
    · exact he ▸ Reachable.refl x
    · exact (single_adj_of_support_ne T F hx hy he).reachable
  · intro x y z hx hy hxz hyz
    by_cases he : x = y
    · exact he ▸ Reachable.refl x
    · exact (show (OrdinaryBlocks.restrictEdges (single T F e) (· ≠ z)).Adj x y
        from ⟨single_adj_of_support_ne T F hx hy he,hxz,hyz⟩).reachable

theorem single_diameter {e : LowEdge T F} {x y : Vertex (V := V) (B := B)}
    (hx : x ∈ (single T F e).support) (hy : y ∈ (single T F e).support) :
    (single T F e).edist x y ≤ 2 := by
  by_cases h : x = y
  · subst y
    simp
  · rw [edist_eq_one_iff_adj.mpr (single_adj_of_support_ne T F hx hy h)]
    decide

theorem single_support_size_le (e : LowEdge T F) : Cardinal.mk (single T F e).support ≤ 2 := by
  classical
  let S := (single T F e).support
  let f (x : S) : Bool := decide (x.val = .inl (left e.val.2))
  have hf : Function.Injective f := by
    have hh (p : S) : p.val = .inl (left e.val.2) ∨ p.val = .inl (right e.val.2) := by
      obtain ⟨w,hw,hp⟩ := (single_support_iff T F).mp p.property
      rw [represent e.val.2,Sym2.mem_iff] at hw
      exact hw.elim (fun h => .inl (hp.trans (congrArg Sum.inl h)))
        (fun h => .inr (hp.trans (congrArg Sum.inl h)))
    intro p q hpq
    apply Subtype.ext
    have h : (p.val = .inl (left e.val.2)) ↔ (q.val = .inl (left e.val.2)) := by
      change decide (p.val = .inl (left e.val.2)) = decide (q.val = .inl (left e.val.2)) at hpq
      simpa only [decide_eq_decide] using hpq
    rcases hh p with hp|hp
    · exact hp.trans (h.mp hp).symm
    · rcases hh q with hq|hq
      · exact (h.mpr hq).trans hq.symm
      · exact hp.trans hq.symm
  have he := Cardinal.lift_mk_le_lift_mk_of_injective hf
  simpa using he

theorem splitComplete_diameter : DiameterTwo (splitComplete T F) := by
  rintro (b|e) x y hx hy
  · exact core_diameter T F b hx hy
  · exact single_diameter T F hx hy

theorem splitComplete_nonseparable (b : Label T F) :
    OrdinaryBlocks.Nonseparable ((splitComplete T F).piece b) := by
  cases b with
  | inl b => exact core_nonseparable T F b
  | inr e => exact single_nonseparable T F e

theorem hub_label {b : B} {n : ℕ} (q : (splitComplete T F).DegreePacket (.inr (b,n))) :
    q.1 = .inl b := by
  rcases q with ⟨(c|e),⟨(x|⟨d,m⟩),h⟩⟩
  · exact congrArg Sum.inl h.1.symm
  · exact congrArg Sum.inl h.1.symm
  · exact h.elim
  · exact h.elim

def hubPacket (b : B) (n : ℕ) :
    (splitComplete T F).DegreePacket (.inr (b,n)) ↪ (core T F b).neighborSet (.inr (b,n)) where
  toFun p := by
    have h := hub_label T F p
    rcases p with ⟨c,q⟩
    change c = .inl b at h
    subst c
    exact q
  inj' p q h := by
    have hp := hub_label T F p
    have hq := hub_label T F q
    rcases p with ⟨c,p⟩
    rcases q with ⟨d,q⟩
    change c = .inl b at hp
    change d = .inl b at hq
    subst c d
    change p = q at h
    subst q
    rfl

theorem hub_packet_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (b : B) (n : ℕ)
    (h : Cardinal.mk (T.members b) < κ) :
    Cardinal.mk ((splitComplete T F).DegreePacket (.inr (b,n))) < κ :=
  (Cardinal.mk_le_of_injective (hubPacket T F b n).injective).trans_lt
    ((Cardinal.mk_subtype_le_of_subset (show (core T F b).neighborSet (.inr (b,n)) ⊆
       (core T F b).support from fun y hy => ⟨.inr (b,n),
        (show (core T F b).Adj (.inr (b,n)) y from hy).symm⟩)).trans_lt (core_support_size_lt T F hκ b h))

theorem splitComplete_vertex_size {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hV : Cardinal.mk V ≤ κ) (hB : Cardinal.mk B ≤ κ) :
    Cardinal.mk (Vertex (V := V) (B := B)) ≤ κ := by
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_prod,
      Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
  exact (add_le_add hV ((mul_le_mul' hB hκ).trans_eq (Cardinal.mul_eq_self hκ))).trans_eq
    (Cardinal.add_eq_self hκ)

theorem splitComplete_label_size {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hB : Cardinal.mk B ≤ κ) (hBlock : ∀ b, Cardinal.mk (T.members b) < κ) :
    Cardinal.mk (Label T F) ≤ κ := by
  have hSlot : Cardinal.mk (WitnessDecoder.EdgeSlot T) ≤ κ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ _ (fun b => (WitnessDecoder.pieceEdge_lt_of_members T hκ (hBlock b)).le)).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hB (le_refl κ)).trans_eq (Cardinal.mul_eq_self hκ.le)
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hB ((Cardinal.mk_subtype_le _).trans hSlot)).trans_eq (Cardinal.add_eq_self hκ.le)

#print axioms splitComplete_nonseparable
#print axioms core_infinite_min_degree
#print axioms hub_packet_lt
#print axioms splitComplete_label_size


section Receive
variable {W I : Type u} {S : System W I} (e : S.Map T)

/-- A guest piece can have a low vertex only when it is exactly an edge.
The proof for printed ordinary blocks uses the actual local degrees. -/
structure TwoPointPiece (b : I) where
  left : W
  right : W
  edge : (S.piece b).Adj left right
  member : ∀ x ∈ S.members b, x = left ∨ x = right

def HasLow (b : I) : Prop := ∃ x ∈ S.members b, F (e.point x)

def EveryLowPieceIsEdge : Prop :=
  ∀ b : I, HasLow T F e b → Nonempty (TwoPointPiece (S := S) b)

variable (hL : EveryLowPieceIsEdge T F e)

noncomputable def selectedPair (b : I) (h : HasLow T F e b) : TwoPointPiece (S := S) b :=
  Classical.choice (hL b h)

def markedPairSlot {b : I} (p : TwoPointPiece (S := S) b) : WitnessDecoder.EdgeSlot T :=
  ⟨e.tag b,midpoint (e.mapEdge p.edge)⟩

theorem markedPairTouchesLow {b : I} (p : TwoPointPiece (S := S) b) (h : HasLow T F e b) :
    ∃ x ∈ (markedPairSlot T e p).2.val, F x := by
  obtain ⟨x,hx,hfx⟩ := h
  rcases p.member x hx with rfl|rfl
  · exact ⟨e.point _,by simp [markedPairSlot,midpoint],hfx⟩
  · exact ⟨e.point _,by simp [markedPairSlot,midpoint],hfx⟩

noncomputable def markedPair (b : I) (h : HasLow T F e b) : LowEdge T F :=
  ⟨markedPairSlot T e (selectedPair T F e hL b h),
    markedPairTouchesLow T F e (selectedPair T F e hL b h) h⟩

noncomputable def splitLabel (b : I) : Label T F := by
  classical
  exact if h : HasLow T F e b then .inr (markedPair T F e hL b h) else .inl (e.tag b)

theorem splitLabel_eq_low {b : I} (h : HasLow T F e b) :
    splitLabel T F e hL b = .inr (markedPair T F e hL b h) := by
  unfold splitLabel
  rw [dite_eq_left h]

theorem splitLabel_eq_high {b : I} (h : ¬HasLow T F e b) :
    splitLabel T F e hL b = .inl (e.tag b) := by
  unfold splitLabel
  rw [dite_eq_right h]

def forgetSplitLabel (a : Label T F) : B :=
  a.elim id (fun e => e.val.1)

theorem forgetSplitLabel_eq (b : I) : forgetSplitLabel T F (splitLabel T F e hL b) = e.tag b := by
  by_cases h : HasLow T F e b
  · rw [splitLabel_eq_low T F e hL h]
    rfl
  · rw [splitLabel_eq_high T F e hL h]
    rfl

theorem splitLabel_injective : Function.Injective (splitLabel T F e hL) := by
  intro a b h
  apply e.tag.injective
  simpa only [forgetSplitLabel_eq T F e hL] using congrArg (forgetSplitLabel T F) h

theorem split_map_mem (hM : WitnessDecoder.NonisolatedMembers S)
    {b : I} {x : W} (hx : x ∈ S.members b) :
    Sum.inl (e.point x) ∈ (splitComplete T F).members (splitLabel T F e hL b) := by
  by_cases hh : HasLow T F e b
  · rw [splitLabel_eq_low T F e hL hh]
    apply (single_support_iff T F).mpr
    refine ⟨e.point x,?_,rfl⟩
    rcases (selectedPair T F e hL b hh).member x hx with he|he
    · simp [he,markedPair,markedPairSlot,midpoint]
    · simp [he,markedPair,markedPairSlot,midpoint]
  · rw [splitLabel_eq_high T F e hL hh]
    change Sum.inl (e.point x) ∈ (core T F (e.tag b)).support
    obtain ⟨y,hy⟩ := hM b x hx
    refine ⟨.inr (e.tag b,0),rfl,e.point y,e.mapEdge hy,?_,?_⟩
    · exact fun h => hh ⟨x,hx,h⟩
    · exact fun h => hh ⟨y,(S.supported hy).2,h⟩

theorem split_map_edge {b : I} {x y : W} (h : (S.piece b).Adj x y) :
    ((splitComplete T F).piece (splitLabel T F e hL b)).Adj (.inl (e.point x)) (.inl (e.point y)) := by
  by_cases hh : HasLow T F e b
  · rw [splitLabel_eq_low T F e hL hh]
    obtain ⟨hx,hy⟩ := S.supported h
    let p := selectedPair T F e hL b hh
    have hEq : s(e.point p.left,e.point p.right) = s(e.point x,e.point y) := by
      rcases p.member x hx with hx|hx <;> rcases p.member y hy with hy|hy
      · exact (h.ne (hx.trans hy.symm)).elim
      · rw [hx,hy]
      · rw [hx,hy,Sym2.eq_swap]
      · exact (h.ne (hx.trans hy.symm)).elim
    exact ⟨hEq,e.point.injective.ne h.ne⟩
  · rw [splitLabel_eq_high T F e hL hh]
    exact ⟨e.mapEdge h, fun hx => hh ⟨x,(S.supported h).1,hx⟩,fun hy => hh ⟨y,(S.supported h).2,hy⟩⟩

theorem split_reflect_edge {b : I} {x y : W} (hx : x ∈ S.members b) (hy : y ∈ S.members b)
    (h : ((splitComplete T F).piece (splitLabel T F e hL b)).Adj (.inl (e.point x)) (.inl (e.point y))) :
    (S.piece b).Adj x y := by
  by_cases hh : HasLow T F e b
  · rw [splitLabel_eq_low T F e hL hh] at h
    let p := selectedPair T F e hL b hh
    have hn : x ≠ y := fun he => h.2 (congrArg e.point he)
    rcases p.member x hx with hx|hx <;> rcases p.member y hy with hy|hy
    · exact (hn (hx.trans hy.symm)).elim
    · simpa only [hx,hy] using p.edge
    · simpa only [hx,hy] using p.edge.symm
    · exact (hn (hx.trans hy.symm)).elim
  · rw [splitLabel_eq_high T F e hL hh] at h
    exact e.reflectEdge hx hy h.1

noncomputable def splitSystemMap (hM : WitnessDecoder.NonisolatedMembers S) :
    S.Map (splitComplete T F) where
  point := ⟨fun x => .inl (e.point x),fun _ _ h => e.point.injective (Sum.inl.inj h)⟩
  tag := ⟨splitLabel T F e hL,splitLabel_injective T F e hL⟩
  mapMem := split_map_mem T F e hL hM
  mapEdge := split_map_edge T F e hL
  reflectEdge := split_reflect_edge T F e hL

include hL in
/-- This step consumes the real old packet bound and yields a single
actual isometric, valency-preserving copy before the final connector. -/
theorem splitUnfold_metric_embedding (hM : WitnessDecoder.NonisolatedMembers S)
    (hInc : S.incidence.Preconnected) (hFree : CycleFree S.incidence)
    (hConn : S.graph.Preconnected) (hTwo : DiameterTwo S) (start : W)
    (hOld : ∀ x, Cardinal.mk (T.DegreePacket (e.point x)) ≤ valency S.graph x)
    (hInf : ∀ x, ¬F (e.point x) → ℵ₀ ≤ valency S.graph x) :
    ∃ f : S.graph ↪g Unfold.allStartGraph (splitComplete T F),
      PreservesEDist S.graph (Unfold.allStartGraph (splitComplete T F)) f ∧
      PreservesValency S.graph (Unfold.allStartGraph (splitComplete T F)) f :=
  Unfold.allStart_embedding _ (splitSystemMap T F e hL hM) hInc hFree start hConn hTwo
    (fun x => old_packet_le_budget T F (e.point x) (hOld x) (hInf x))

#print axioms splitSystemMap
#print axioms splitUnfold_metric_embedding

end Receive


section ActualWitness
open WitnessDecoder

variable {G : SimpleGraph V} {H : SimpleGraph B}

def finiteAmbient (H : SimpleGraph B) (x : B) : Prop := valency H x < ℵ₀

abbrev decodedCompleted (H : SimpleGraph B) := splitComplete (decoded H) (finiteAmbient H)

theorem decodedCompleted_packet_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hCap : ∀ x, valency H x < κ) (x : Vertex (V := B) (B := B)) :
    Cardinal.mk ((decodedCompleted H).DegreePacket x) < κ := by
  rcases x with (x|⟨x,n⟩)
  · exact (old_packet_le_budget (decoded H) (finiteAmbient H) x
      (packet_le_ambient H x) (fun h => le_of_not_gt h)).trans_lt (hCap x)
  · exact hub_packet_lt (decoded H) (finiteAmbient H) hκ x n (endpointSet_lt_cap H x hκ (hCap x))

theorem decodedCompleted_size_budget {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hB : Cardinal.mk B ≤ κ) (hCap : ∀ x, valency H x < κ) :
    Cardinal.mk (Σ r : Vertex (V := B) (B := B), Unfold.PointCopy (decodedCompleted H) r) ≤ κ :=
  Unfold.allStart_size _ hκ.le (splitComplete_vertex_size hκ.le hB hB)
    (splitComplete_label_size _ _ hκ hB (fun x => endpointSet_lt_cap H x hκ (hCap x)))

theorem decodedCompleted_unfold_strict_cap {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hCap : ∀ x, valency H x < κ)
    (x : Σ r : Vertex (V := B) (B := B), Unfold.PointCopy (decodedCompleted H) r) :
    valency (Unfold.allStartGraph (decodedCompleted H)) x < κ :=
  Unfold.allStart_strict_cap _ κ (decodedCompleted_packet_lt hκ hCap) x

theorem trueBlock_sup_hasNeighborhood (G : SimpleGraph V) :
    NonisolatedMembers (OrdinaryBlocks.system G) := by
  intro b x hx
  exact hx

/-- The printed local minimum-degree condition on every nonbridge block.
The graph on the actual support of a block is used in its degree test. -/
def InternalMinDegree (G : SimpleGraph V) : Prop :=
  ∀ K : SimpleGraph V, OrdinaryBlocks.IsMaximalBlock G K →
    (∀ a ∈ K.edgeSet, ¬G.IsBridge a) →
    ∀ x : K.support, ℵ₀ ≤ valency (K.induce K.support) x

theorem nontrivial_tag_no_bridge {b : OrdinaryBlocks.Tag G}
    (h : Nontrivial (OrdinaryBlocks.piece G b).edgeSet) :
    ∀ a ∈ (OrdinaryBlocks.piece G b).edgeSet, ¬G.IsBridge a := by
  intro a ha hb
  let e : G.edgeSet := ⟨a,edgeSet_mono (OrdinaryBlocks.piece_le G b) ha⟩
  obtain ⟨d,f,hdf⟩ := h.exists_pair_ne
  have hod (p : (OrdinaryBlocks.piece G b).edgeSet) :
      p.val = a := by
    let o : G.edgeSet := ⟨p.val,edgeSet_mono (OrdinaryBlocks.piece_le G b) p.property⟩
    have he := (OrdinaryBlocks.mem_piece_edges_iff G e).mp ha
    have ho := (OrdinaryBlocks.mem_piece_edges_iff G o).mp p.property
    exact congrArg Subtype.val (OrdinaryBlocks.bridge_tag_subsingleton G e hb (he.trans ho.symm)).symm
  exact hdf (Subtype.ext ((hod d).trans (hod f).symm))

theorem singleton_piece_data {b : OrdinaryBlocks.Tag G}
    (h : ¬Nontrivial (OrdinaryBlocks.piece G b).edgeSet) :
    Nonempty (TwoPointPiece (S := OrdinaryBlocks.system G) b) := by
  have hSub := not_nontrivial_iff_subsingleton.mp h
  obtain ⟨a,z,ha,hz,hne⟩ := OrdinaryBlocks.tag_two_points G b
  obtain ⟨c,hac⟩ := ha
  refine ⟨⟨a,c,hac,?_⟩⟩
  intro x hx
  obtain ⟨y,hxy⟩ := hx
  have he := congrArg Subtype.val (hSub.allEq (midpoint hxy) (midpoint hac))
  change s(x,y) = s(a,c) at he
  exact (Sym2.eq_iff.mp he).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

theorem inf_of_decoded_high {W I : Type u} {S : System W I}
    (hFree : CycleFree S.incidence) (f : code S ↪g H)
    (hf : PreservesValency (code S) H f) (x : W)
    (hHigh : ¬finiteAmbient H (f (original S x))) : ℵ₀ ≤ valency S.graph x := by
  by_contra! hl
  apply hHigh
  unfold finiteAmbient
  rw [← hf _,original_valency S hFree]
  exact Cardinal.add_lt_aleph0 hl hl

theorem decoded_orig_low_piece (hMin : InternalMinDegree G)
    (f : code (OrdinaryBlocks.system G) ↪g H)
    (hf : PreservesValency (code (OrdinaryBlocks.system G)) H f) :
    EveryLowPieceIsEdge (decoded H) (finiteAmbient H)
      (codeMap _ (OrdinaryBlocks.incidence_cycleFree G) (trueBlock_sup_hasNeighborhood G) f hf) := by
  intro b hb
  obtain ⟨x,hx,hfx⟩ := hb
  apply singleton_piece_data
  intro hTr
  let K := OrdinaryBlocks.piece G b
  have h : ℵ₀ ≤ valency (K.induce K.support) ⟨x,hx⟩ :=
    hMin K (OrdinaryBlocks.piece_maximal G b) (nontrivial_tag_no_bridge hTr) ⟨x,hx⟩
  have he := (Embedding.induce (G := K) K.support).mapNeighborSet ⟨x,hx⟩
  have hK : ℵ₀ ≤ valency K x := h.trans (Cardinal.mk_le_of_injective he.injective)
  have hKG : ℵ₀ ≤ valency (OrdinaryBlocks.system G).graph x :=
    hK.trans (all_neighbor_degree_mono ((OrdinaryBlocks.system G).piece_le b) x)
  change valency H (f (original (OrdinaryBlocks.system G) x)) < ℵ₀ at hfx
  rw [← hf _,original_valency _ (OrdinaryBlocks.incidence_cycleFree G)] at hfx
  exact ((hKG.trans le_self_add).not_gt hfx)

theorem decodedCompleted_receives_ordinary (hConn : G.Connected)
    (hTwo : DiameterTwo (OrdinaryBlocks.system G)) (hMin : InternalMinDegree G)
    (f : code (OrdinaryBlocks.system G) ↪g H)
    (hf : PreservesValency (code (OrdinaryBlocks.system G)) H f) :
    ∃ g : G ↪g Unfold.allStartGraph (decodedCompleted H),
      PreservesEDist G (Unfold.allStartGraph (decodedCompleted H)) g ∧
      PreservesValency G (Unfold.allStartGraph (decodedCompleted H)) g := by
  let S := OrdinaryBlocks.system G
  have hEq : S.graph = G := OrdinaryBlocks.system_graph G
  have hSC : S.graph.Connected := hEq.symm ▸ hConn
  have hM : NonisolatedMembers S := trueBlock_sup_hasNeighborhood G
  have hFree : CycleFree S.incidence := OrdinaryBlocks.incidence_cycleFree G
  have hN (b : OrdinaryBlocks.Tag G) : (S.members b).Nonempty := by
    obtain ⟨x,_,hx,_,_⟩ := OrdinaryBlocks.tag_two_points G b
    exact ⟨x,hx⟩
  have hInc := incidence_preconnected S hSC.preconnected hN
  let e := codeMap S hFree hM f hf
  have hL := decoded_orig_low_piece hMin f hf
  have h := splitUnfold_metric_embedding (decoded H) (finiteAmbient H) e hL hM hInc hFree
    hSC.preconnected hTwo (Classical.choice hConn.nonempty) (packet_le_original S hFree f hf)
    (inf_of_decoded_high hFree f hf)
  rwa [hEq] at h

#print axioms decodedCompleted_packet_lt
#print axioms decodedCompleted_size_budget
#print axioms decoded_orig_low_piece
#print axioms decodedCompleted_receives_ordinary

end ActualWitness

end IU.Root.BlockIncidence.InternalSparse.SplitCompletion

