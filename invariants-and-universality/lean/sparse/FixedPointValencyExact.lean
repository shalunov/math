module
public import DegreeThresholdRemoval

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.FixedPoint
open DegreeThreshold OneCut
noncomputable section

/-- Usual forest predicate: no finite simple cycle, with no local
finiteness assumption. -/
def Forest {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ ⦃x : V⦄ (p : G.Walk x x), ¬ p.IsCycle

variable {I : Type u} (b : I → Cardinal.{u})

abbrev Leaves := Σ i : I, (b i).out
abbrev StarVert := Option (I ⊕ Leaves b)

def origin : StarVert b := none
def hub (i : I) : StarVert b := some (.inl i)
def tip (i : I) (j : (b i).out) : StarVert b := some (.inr ⟨i,j⟩)

def starAdj : StarVert b → StarVert b → Prop
  | none,some (.inl _) | some (.inl _),none => True
  | some (.inl i),some (.inr ⟨j,_⟩) | some (.inr ⟨j,_⟩),some (.inl i) => i = j
  | _,_ => False

def starGraph : SimpleGraph (StarVert b) where
  Adj := starAdj b
  symm := by
    constructor
    rintro (_|(i|⟨i,x⟩)) (_|(j|⟨j,y⟩)) h <;> exact h
  loopless := by
    constructor
    rintro (_|(_|⟨i,x⟩)) h <;> exact h

theorem origin_neighbors (x : StarVert b) : (starGraph b).Adj (origin b) x ↔ ∃ i, x = hub b i := by
  rcases x with (_|(i|⟨i,x⟩))
  · simp [starGraph,origin,hub]
  · exact ⟨fun _ => ⟨i,rfl⟩,fun _ => trivial⟩
  · simp [starGraph,starAdj,origin,hub]

theorem tip_neighbors (i : I) (j : (b i).out) (x : StarVert b) :
    (starGraph b).Adj (tip b i j) x ↔ x = hub b i := by
  rcases x with (_|(k|⟨k,x⟩))
  · simp [starGraph,starAdj,tip,hub]
  · simp [starGraph,starAdj,tip,hub,eq_comm]
  · simp [starGraph,starAdj,tip,hub]

theorem hub_neighbors (i : I) (x : StarVert b) :
    (starGraph b).Adj (hub b i) x ↔ x = origin b ∨ ∃ j, x = tip b i j := by
  rcases x with (_|(k|⟨k,y⟩))
  · exact ⟨fun _ => Or.inl rfl,fun _ => trivial⟩
  · simp [starGraph,starAdj,tip,hub,origin]
  · constructor
    · intro h
      change i = k at h
      subst k
      exact Or.inr ⟨y,rfl⟩
    · rintro (h|⟨j,h⟩)
      · contradiction
      · have q := congrArg (fun z : StarVert b => (z.map (Sum.elim id Sigma.fst))) h
        exact (Option.some.inj q).symm

def originStar : I ≃ (starGraph b).neighborSet (origin b) :=
  Equiv.ofBijective (fun i => ⟨hub b i,trivial⟩)
    ⟨fun _ _ h => Sum.inl.inj (Option.some.inj (congrArg Subtype.val h)),by
      rintro ⟨x,hx⟩
      obtain ⟨i,hi⟩ := (origin_neighbors b x).mp hx
      exact ⟨i,Subtype.ext hi.symm⟩⟩

def hubStar (i : I) : Option (b i).out ≃ (starGraph b).neighborSet (hub b i) :=
  Equiv.ofBijective (fun j => match j with
    | none => ⟨origin b,trivial⟩
    | some x => ⟨tip b i x,rfl⟩)
    ⟨by
      rintro (_|x) (_|y) h
      · rfl
      · have he : (none : StarVert b) = tip b i y := congrArg (fun z : (starGraph b).neighborSet (hub b i) => z.val) h
        simp [tip] at he
      · have he : tip b i x = (none : StarVert b) := congrArg (fun z : (starGraph b).neighborSet (hub b i) => z.val) h
        simp [tip] at he
      · exact congrArg some (heq_iff_eq.mp (Sigma.mk.inj_iff.mp
          (Sum.inr.inj (Option.some.inj (congrArg Subtype.val h)))).2),
    by
      rintro ⟨x,hx⟩
      rcases (hub_neighbors b i x).mp hx with h|⟨j,h⟩
      · exact ⟨none,Subtype.ext h.symm⟩
      · exact ⟨some j,Subtype.ext h.symm⟩⟩

theorem origin_degree : valency (starGraph b) (origin b) = Cardinal.mk I :=
  (Cardinal.mk_congr (originStar b)).symm

theorem hub_degree (i : I) (hi : ℵ₀ ≤ b i) :
    valency (starGraph b) (hub b i) = b i := by
  change Cardinal.mk ((starGraph b).neighborSet (hub b i)) = _
  rw [← Cardinal.mk_congr (hubStar b i),Cardinal.mk_option,Cardinal.mk_out,Cardinal.add_one_eq hi]

theorem tip_degree (i : I) (j : (b i).out) : valency (starGraph b) (tip b i j) = 1 := by
  rw [valency,show (starGraph b).neighborSet (tip b i j) = {hub b i} from
    Set.ext (tip_neighbors b i j),Cardinal.mk_singleton]

theorem star_forest : Forest (starGraph b) := by
  classical
  have not_tip (i : I) (j : (b i).out) (p : (starGraph b).Walk (tip b i j) (tip b i j)) :
      ¬ p.IsCycle := by
    intro h
    have n := h.three_le_length
    have a : p.getVert 1 = hub b i := (tip_neighbors b i j _).mp (by
      simpa using p.adj_getVert_succ (i := 0) (by omega))
    have hz : p.getVert (p.length - 1) = hub b i := (tip_neighbors b i j _).mp (by
      have H := (p.adj_getVert_succ (i := p.length-1) (by omega)).symm
      rwa [show p.length - 1 + 1 = p.length by omega,SimpleGraph.Walk.getVert_length] at H)
    have hbad := h.getVert_injOn (show 1 ∈ {k : ℕ | 1 ≤ k ∧ k ≤ p.length} by simp; omega)
      (show p.length-1 ∈ {k : ℕ | 1 ≤ k ∧ k ≤ p.length} by simp; omega) (a.trans hz.symm)
    omega
  have not_root (p : (starGraph b).Walk (origin b) (origin b)) : ¬ p.IsCycle := by
    intro h
    have n := h.three_le_length
    obtain ⟨i,hi⟩ := (origin_neighbors b _).mp (by
      simpa using p.adj_getVert_succ (i := 0) (by omega))
    have a := p.adj_getVert_succ (i := 1) (by omega)
    rw [hi] at a
    rcases (hub_neighbors b i _).mp a with ha|⟨j,hj⟩
    · have H := h.getVert_injOn' (show 2 ∈ {x : ℕ | x ≤ p.length - 1} by simp; omega)
        (show 0 ∈ {x : ℕ | x ≤ p.length - 1} by simp) (ha.trans (p.getVert_zero).symm)
      omega
    · have hmem := p.getVert_mem_support 2
      rw [hj] at hmem
      exact not_tip i j (p.rotate (tip b i j) hmem) ((SimpleGraph.Walk.isCycle_rotate hmem).mpr h)
  rintro (_|(i|⟨i,j⟩)) p h
  · exact not_root p h
  · have n := h.three_le_length
    have ha : (starGraph b).Adj (hub b i) (p.getVert 1) := by
      simpa [hub] using p.adj_getVert_succ (i := 0) (by omega)
    rcases (hub_neighbors b i _).mp ha with hx|⟨j,hx⟩
    · have hm := p.getVert_mem_support 1
      rw [hx] at hm
      exact not_root (p.rotate (origin b) hm) ((SimpleGraph.Walk.isCycle_rotate hm).mpr h)
    · have hm := p.getVert_mem_support 1
      rw [hx] at hm
      exact not_tip i j (p.rotate (tip b i j) hm) ((SimpleGraph.Walk.isCycle_rotate hm).mpr h)
  · exact not_tip i j p h

def originWalk : (x : StarVert b) → (starGraph b).Walk (origin b) x
  | none => .nil
  | some (.inl i) => .cons (show (starGraph b).Adj (origin b) (hub b i) from trivial) .nil
  | some (.inr ⟨i,j⟩) => .cons (show (starGraph b).Adj (origin b) (hub b i) from trivial)
      (.cons (show (starGraph b).Adj (hub b i) (tip b i j) from rfl) .nil)

theorem star_connected : (starGraph b).Connected := by
  let _ : Nonempty (StarVert b) := ⟨origin b⟩
  exact ⟨fun x y => (originWalk b x).reachable.symm.trans (originWalk b y).reachable⟩

structure StarScales (κ : Cardinal.{u}) : Prop where
  lambdaInfinite : ℵ₀ ≤ κ
  infinite : ∀ i, ℵ₀ ≤ b i
  below : ∀ i, b i < κ
  indexLe : Cardinal.mk I ≤ κ
  cofinal : (⨆ i, b i) = κ

theorem star_radius {κ : Cardinal.{u}} (s : StarScales b κ) (hI : ℵ₀ ≤ Cardinal.mk I) :
    (starGraph b).radius = 2 := by
  let _ : Infinite I := Cardinal.aleph0_le_mk_iff.mp hI
  let item (i : I) : (b i).out := Classical.choice (Cardinal.mk_ne_zero_iff.mp
    ((Cardinal.mk_out _).trans_ne (Cardinal.aleph0_pos.trans_le (s.infinite i)).ne.symm))
  rw [SimpleGraph.radius_eq_iInf_iSup_edist]
  apply le_antisymm
  · refine (iInf_le _ (origin b)).trans (iSup_le fun x => ?_)
    have hh := (originWalk b x).edist_le
    refine hh.trans ?_
    rcases x with (_|(_|⟨i,j⟩))
    · change (0 : ℕ∞) ≤ 2; decide
    · change (1 : ℕ∞) ≤ 2; decide
    · change (2 : ℕ∞) ≤ 2; decide
  · apply le_iInf
    intro x
    obtain ⟨y,hn,ha⟩ : ∃ y, x ≠ y ∧ ¬ (starGraph b).Adj x y := by
      rcases x with (_|(i|⟨i,j⟩))
      · obtain ⟨i⟩ := (show Nonempty I from inferInstance)
        exact ⟨tip b i (item i),by simp [tip], fun h => h⟩
      · obtain ⟨k,hk⟩ := exists_ne i
        exact ⟨hub b k,fun h => hk ((Sum.inl.inj (Option.some.inj h)).symm),fun h => h⟩
      · exact ⟨origin b,by simp [origin],fun h => h⟩
    refine (show (2 : ℕ∞) ≤ (starGraph b).edist x y from ?_).trans (le_iSup _ y)
    exact Order.add_one_le_of_lt (lt_of_not_ge (fun h => ((SimpleGraph.edist_le_one_iff_adj_or_eq.mp h).elim ha hn)))

theorem star_size {κ : Cardinal.{u}} (s : StarScales b κ) (hI : ℵ₀ ≤ Cardinal.mk I) :
    Cardinal.mk (StarVert b) = κ := by
  have hJ := s.indexLe
  have hLeaves : Cardinal.mk (Leaves b) = κ := by
    change Cardinal.mk (Σ i : I, (b i).out) = κ
    rw [Cardinal.mk_sigma]
    simp only [Cardinal.mk_out]
    exact (Cardinal.sum_eq_iSup_of_mk_le_iSup hI (s.cofinal ▸ hJ)).trans s.cofinal
  simp only [StarVert,Cardinal.mk_option,Cardinal.mk_sum,Cardinal.lift_id,hLeaves]
  exact ((add_le_add hJ le_rfl).trans_eq (Cardinal.add_eq_self s.lambdaInfinite) |> fun h =>
      (add_le_add h le_rfl).trans_eq (Cardinal.add_one_eq s.lambdaInfinite)).antisymm
    (le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le))

theorem star_cap {κ : Cardinal.{u}} (s : StarScales b κ) (hκI : Cardinal.mk I < κ)
    (x : StarVert b) : valency (starGraph b) x < κ := by
  rcases x with (_|(i|⟨i,j⟩))
  · exact (origin_degree b).trans_lt hκI
  · exact (hub_degree b i (s.infinite i)).trans_lt (s.below i)
  · exact (tip_degree b i j).trans_lt (Cardinal.one_lt_aleph0.trans_le s.lambdaInfinite)

abbrev Colors (κ : Cardinal.{u}) := κ.ord.ToType
abbrev Seq (κ : Cardinal.{u}) := κ.ord.cof.out → Colors κ
abbrev Indices (κ : Cardinal.{u}) := κ.ord.cof.out ⊕ κ.ord.cof.out

def palette {κ : Cardinal.{u}} (x : Colors κ) : Cardinal.{u} := ℵ_ (Ordinal.ToType.toOrd x).val

theorem palette_inj (κ : Cardinal.{u}) : Function.Injective (palette (κ := κ)) := by
  intro x y h
  apply (Ordinal.ToType.mk (o := κ.ord)).symm.injective
  exact Subtype.ext (Cardinal.aleph.injective h)

theorem palette_below {κ : Cardinal.{u}} (hfix : ℵ_ κ.ord = κ) (x : Colors κ) :
    palette x < κ :=
  (Cardinal.aleph_lt_aleph.mpr (Ordinal.ToType.toOrd x).property).trans_eq hfix

theorem palette_mono {κ : Cardinal.{u}} : Monotone (palette (κ := κ)) := by
  intro x y h
  exact Cardinal.aleph.monotone ((Ordinal.ToType.mk (o := κ.ord)).symm.monotone h)

theorem seed_exists {κ : Cardinal.{u}} (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ) :
    ∃ c : Seq κ, (⨆ i, palette (c i)) = κ := by
  obtain ⟨J,hJ,hJc⟩ := Order.exists_cof_eq (Colors κ)
  have hj : Cardinal.mk J = κ.ord.cof := hJc.trans (Ordinal.cof_toType κ.ord)
  let e : κ.ord.cof.out ≃ J := (Cardinal.eq.mp ((Cardinal.mk_out _).trans hj.symm)).some
  let c : Seq κ := fun i => (e i).val
  let d : κ.ord.cof.out → Cardinal.{u} := fun i => palette (c i)
  have hB : BddAbove (Set.range d) := ⟨κ,by
    rintro _ ⟨i,rfl⟩
    exact (palette_below hfix (c i)).le⟩
  refine ⟨c,le_antisymm (ciSup_le' fun i => (palette_below hfix (c i)).le) ?_⟩
  by_contra! h
  let a := Order.succ (⨆ i, d i)
  have ha : a < κ := hκ.isSuccLimit.succ_lt h
  let x : Colors κ := Ordinal.ToType.mk ⟨a.ord,Cardinal.ord_lt_ord.mpr ha⟩
  obtain ⟨y,hy,hxy⟩ := hJ x
  let i : κ.ord.cof.out := e.symm ⟨y,hy⟩
  have hy' : c i = y := congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  have hpx : a ≤ palette x := by
    change a ≤ ℵ_ (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨a.ord,Cardinal.ord_lt_ord.mpr ha⟩)).val
    rw [OrderIso.symm_apply_apply]
    exact (Cardinal.card_ord a).symm.trans_le (Ordinal.card_le_aleph _)
  have hd : a ≤ d i := hpx.trans (palette_mono (hy'.symm ▸ hxy))
  exact (not_le_of_gt (Order.lt_succ _)) (hd.trans (le_ciSup hB i))

def arms {κ : Cardinal.{u}} (c a : Seq κ) : Indices κ → Cardinal.{u}
  | .inl i => palette (c i)
  | .inr i => palette (a i)

theorem number_arms {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    Cardinal.mk (Indices κ) = κ.ord.cof := by
  simp only [Indices,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_out]
  exact Cardinal.add_eq_self (cof_infinite hκ)

theorem arms_scales {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hfix : ℵ_ κ.ord = κ) (c a : Seq κ) (hc : (⨆ i, palette (c i)) = κ) :
    StarScales (arms c a) κ := by
  have hinf : ∀ i, ℵ₀ ≤ arms c a i := by
    rintro (i|i) <;> exact Cardinal.aleph0_le_aleph _
  have hb : ∀ i, arms c a i < κ := by
    rintro (i|i) <;> exact palette_below hfix _
  have H : BddAbove (Set.range (arms c a)) := ⟨κ,by rintro _ ⟨i,rfl⟩; exact (hb i).le⟩
  have he : (⨆ i, arms c a i) = κ := by
    apply (ciSup_le' fun i => (hb i).le).antisymm
    exact hc.symm.trans_le (ciSup_le' (fun i => le_ciSup H (.inl i)))
  exact ⟨hκ.aleph0_le,hinf,hb,(number_arms hκ).trans_le hκ.cof_ord_lt.le,he⟩

abbrev TestGuest (κ : Cardinal.{u}) := {G : CappedGraph κ //
  Cardinal.mk G.val.verts = κ ∧ G.val.graph.Connected ∧ Forest G.val.graph ∧ G.val.graph.radius = 2}

def TestCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : TestGuest κ) (H : GraphCode κ) => UnrootedValMode false G.val.val H) q

def testCode {κ : Cardinal.{u}} (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ)
    (c a : Seq κ) (hc : (⨆ i, palette (c i)) = κ) : TestGuest κ := by
  let b := arms c a
  let s := arms_scales hκ hfix c a hc
  have hI : ℵ₀ ≤ Cardinal.mk (Indices κ) := (cof_infinite hκ).trans_eq (number_arms hκ).symm
  have hSize := star_size b s hI
  let e := GraphCode.normalIso (starGraph b) hSize.le
  let T := GraphCode.ofGraph (starGraph b) hSize.le
  refine ⟨⟨T,fun x => (valency_iso e.symm x).trans_lt
    (star_cap b s ((number_arms hκ).trans_lt hκ.cof_ord_lt) (e.symm x))⟩,
    (Cardinal.mk_congr e.toEquiv).symm.trans hSize,
    SimpleGraph.Connected.map e.toHom e.surjective (star_connected b),?_,?_⟩
  · intro x p hp
    exact star_forest b (p.map e.symm.toHom) (hp.map e.symm.injective)
  · rw [show T.graph.radius = (starGraph b).radius from ?_]
    · exact star_radius b s hI
    · rw [SimpleGraph.radius_eq_iInf_iSup_edist,SimpleGraph.radius_eq_iInf_iSup_edist,
        ← e.surjective.iInf_comp (fun x => ⨆ y,T.graph.edist x y)]
      apply iInf_congr
      intro x
      rw [← e.surjective.iSup_comp (T.graph.edist (e x))]
      exact iSup_congr (preservesEDist_of_iso e x)

section Readout
variable {κ : Cardinal.{u}}

def seen (H : GraphCode κ) (v : H.verts) : Set (Colors κ) :=
  {d | ∃ y : H.graph.neighborSet v, valency H.graph y.val = palette d}

theorem seen_le (H : GraphCode κ) (v : H.verts) :
    Cardinal.mk (seen H v) ≤ valency H.graph v := by
  refine Cardinal.mk_le_of_injective (f := fun d : seen H v => d.property.choose) ?_
  intro a b he
  apply Subtype.ext
  apply palette_inj κ
  calc
    palette a.val = valency H.graph a.property.choose.val := a.property.choose_spec.symm
    _ = valency H.graph b.property.choose.val := congrArg (fun y : H.graph.neighborSet v => valency H.graph y.val) he
    _ = palette b.val := b.property.choose_spec

theorem test_read (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ)
    {c a : Seq κ} (hc : (⨆ i, palette (c i)) = κ) {H : GraphCode κ}
    (h : UnrootedValMode false (testCode hκ hfix c a hc).val.val H) :
    ∃ v : H.verts, valency H.graph v = κ.ord.cof ∧ ∀ i, a i ∈ seen H v := by
  let b := arms c a
  let s := arms_scales hκ hfix c a hc
  have hI : ℵ₀ ≤ Cardinal.mk (Indices κ) := (cof_infinite hκ).trans_eq (number_arms hκ).symm
  let e := GraphCode.normalIso (starGraph b) (star_size b s hI).le
  obtain ⟨f,hf,_⟩ := h
  let g : starGraph b ↪g H.graph := f.comp e.toEmbedding
  have hg : PreservesValency (starGraph b) H.graph g := fun x =>
    (valency_iso e x).trans (hf (e x))
  refine ⟨g (origin b),(hg _).symm.trans ((origin_degree b).trans (number_arms hκ)),fun i => ?_⟩
  let j : Indices κ := .inr i
  exact ⟨⟨g (hub b j),g.map_adj_iff.mpr (trivial : (starGraph b).Adj (origin b) (hub b j))⟩,
    (hg _).symm.trans (hub_degree b j (s.infinite j))⟩

abbrev Roots (E : Set (GraphCode κ)) :=
  Σ H : E, {v : H.val.verts // valency H.val.graph v = κ.ord.cof}

def rootSeen {E : Set (GraphCode κ)} (r : Roots E) : Set (Colors κ) :=
  seen r.1.val r.2.val

theorem rootSeen_le {E : Set (GraphCode κ)} (r : Roots E) :
    Cardinal.mk (rootSeen r) ≤ κ.ord.cof :=
  (seen_le r.1.val r.2.val).trans_eq r.2.property

theorem roots_le {E : Set (GraphCode κ)} {q : Cardinal.{u}} (hE : Cardinal.mk E ≤ q) :
    Cardinal.mk (Roots E) ≤ q * κ := by
  change Cardinal.mk (Σ H : E, {v : H.val.verts // valency H.val.graph v = κ.ord.cof}) ≤ _
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => κ) (fun H => ?_)).trans ?_
  · exact (Cardinal.mk_subtype_le _).trans H.val.cardVertsLe
  · rw [Cardinal.sum_const']
    exact mul_le_mul' hE le_rfl

theorem receiver_reads_all (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ)
    (E : Set (GraphCode κ))
    (hE : ∀ X : TestGuest κ, ∃ H ∈ E, UnrootedValMode false X.val.val H) :
    ∀ a : Seq κ, ∃ r : Roots E, ∀ i, a i ∈ rootSeen r := by
  obtain ⟨c,hc⟩ := seed_exists hκ hfix
  intro a
  obtain ⟨H,hH,h⟩ := hE (testCode hκ hfix c a hc)
  obtain ⟨v,hv,hh⟩ := test_read hκ hfix hc h
  exact ⟨⟨⟨H,hH⟩,⟨v,hv⟩⟩,hh⟩

theorem diagonal_sets (hκ : κ.IsSingular) {R : Type u} (hR : Cardinal.mk R ≤ κ)
    (P : R → Set (Colors κ)) (hP : ∀ r, Cardinal.mk (P r) ≤ κ.ord.cof) :
    ∃ a : Seq κ, ∀ r : R, ∃ i, a i ∉ P r := by
  obtain ⟨A,allows,_,hA,hsmall,_,hcover⟩ := cumulative_bank (X := R) hκ hR
  let L (j : A) : Set (Colors κ) := ⋃ r : {r : R // allows j r}, P r.val
  have hL (j : A) : Cardinal.mk (L j) < κ := by
    have hu : (⨆ r : {r : R // allows j r}, Cardinal.mk (P r.val)) < κ :=
      (ciSup_le' (fun r : {r : R // allows j r} => hP r.val)).trans_lt hκ.cof_ord_lt
    exact (Cardinal.mk_iUnion_le (fun r : {r : R // allows j r} => P r.val)).trans_lt
      (Cardinal.mul_lt_of_lt hκ.aleph0_le (hsmall j) hu)
  have hMiss (j : A) : ∃ x : Colors κ, x ∉ L j := by
    by_contra! hh
    have he : L j = Set.univ := Set.eq_univ_of_forall hh
    have hw : Cardinal.mk (L j) = κ :=
      (congrArg (fun s : Set (Colors κ) => Cardinal.mk s) he).trans
        ((Cardinal.mk_univ).trans (Cardinal.mk_ord_toType κ))
    exact (hL j).ne hw
  let e : κ.ord.cof.out ≃ A := (Cardinal.eq.mp ((Cardinal.mk_out _).trans hA.symm)).some
  let a : Seq κ := fun i => (hMiss (e i)).choose
  refine ⟨a,fun r => ?_⟩
  obtain ⟨j,hj,_⟩ := hcover r r
  have hb : allows (e (e.symm j)) r := by simpa only [e.apply_symm_apply] using hj
  refine ⟨e.symm j,fun hr => (hMiss (e (e.symm j))).choose_spec ?_⟩
  change (hMiss (e (e.symm j))).choose ∈ (⋃ s : {s : R // allows (e (e.symm j)) s}, P s.val)
  exact Set.mem_iUnion.mpr ⟨⟨r,hb⟩,hr⟩

theorem outside_kappa (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ) {q : Cardinal.{u}}
    (h : TestCover κ q) : κ < q := by
  by_contra! hq
  obtain ⟨E,hE,hCover⟩ := h
  have hr := (roots_le hE).trans ((mul_le_mul' hq le_rfl).trans_eq (Cardinal.mul_eq_self hκ.aleph0_le))
  obtain ⟨a,ha⟩ := diagonal_sets hκ (R := Roots E) hr rootSeen rootSeen_le
  obtain ⟨r,h⟩ := receiver_reads_all hκ hfix E hCover a
  obtain ⟨i,hi⟩ := ha r
  exact hi (h i)

theorem sequence_budget (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ) {q : Cardinal.{u}}
    (h : TestCover κ q) : κ ^ κ.ord.cof ≤ (q * κ) * 2 ^ κ.ord.cof := by
  obtain ⟨E,hE,hCover⟩ := h
  let Q (r : Roots E) : Set (Seq κ) := {a | ∀ i, a i ∈ rootSeen r}
  have hQ (r : Roots E) : Cardinal.mk (Q r) ≤ 2 ^ κ.ord.cof := by
    let F (a : Q r) (i : κ.ord.cof.out) : rootSeen r := ⟨a.val i,a.property i⟩
    have hF : Function.Injective F := by
      intro a b he
      exact Subtype.ext (funext (fun i => congrArg (fun w : κ.ord.cof.out → rootSeen r => (w i).val) he))
    refine (Cardinal.mk_le_of_injective hF).trans ?_
    rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out]
    exact (Cardinal.power_le_power_right (rootSeen_le r)).trans_eq (Cardinal.power_self_eq (cof_infinite hκ))
  have hunion : (⋃ r, Q r) = Set.univ :=
    Set.eq_univ_of_forall (fun a => Set.mem_iUnion.mpr (receiver_reads_all hκ hfix E hCover a))
  have hb := (Cardinal.mk_iUnion_le Q).trans
    (mul_le_mul' (roots_le hE) (ciSup_le' hQ))
  rw [hunion,Cardinal.mk_univ] at hb
  rwa [Seq,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType,Cardinal.mk_out] at hb

theorem many_sequences (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ)
    (hPow : 2 ^ κ.ord.cof < κ ^ κ.ord.cof) {q : Cardinal.{u}} (h : TestCover κ q) :
    κ ^ κ.ord.cof ≤ q := by
  by_contra! hq
  have hκ' := Cardinal.lt_power_cof_ord hκ.aleph0_le
  have hInf := hκ.aleph0_le.trans hκ'.le
  exact (not_le_of_gt (Cardinal.mul_lt_of_lt hInf (Cardinal.mul_lt_of_lt hInf hq hκ') hPow))
    (sequence_budget hκ hfix h)

end Readout

def ForestGuest (κ : Cardinal.{u}) := {G : CappedGraph κ // Forest G.val.graph}

def ForestCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : ForestGuest κ) => UnrootedValMode true G.val.val H.val.val) q

theorem test_of_forest {κ q : Cardinal.{u}} (h : ForestCover κ q) : TestCover κ q :=
  cofinalAt_of_coding (fun T : TestGuest κ => (⟨T.val,T.property.2.2.1⟩ : ForestGuest κ))
    (fun H : ForestGuest κ => H.val.val)
    (fun _ _ ⟨f,hf,_⟩ => ⟨f,hf,fun he => Bool.noConfusion he⟩) q h

theorem test_of_all {κ q : Cardinal.{u}} (h : AllInternalCover κ q) : TestCover κ q :=
  cofinalAt_of_coding (fun T : TestGuest κ => T.val) (fun H : CappedGraph κ => H.val)
    (fun _ _ h => h) q h

theorem strong_limit_power {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hfix : ℵ_ κ.ord = κ) (hStrong : κ.IsStrongLimit) :
    κ ^ κ.ord.cof = 2 ^ κ := by
  apply ((Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hκ.aleph0_le).ne.symm
    hκ.cof_ord_lt.le).trans_eq (Cardinal.power_self_eq hκ.aleph0_le)).antisymm
  obtain ⟨c,hc⟩ := seed_exists hκ hfix
  let f : κ.ord.cof.out → Cardinal.{u} := fun i => palette (c i)
  have hδ : ℵ₀ ≤ Cardinal.mk κ.ord.cof.out := (cof_infinite hκ).trans_eq (Cardinal.mk_out _).symm
  have hδκ : Cardinal.mk κ.ord.cof.out ≤ iSup f := (Cardinal.mk_out _).trans_le
    (hκ.cof_ord_lt.le.trans_eq hc.symm)
  have hs : Cardinal.sum f = κ := (Cardinal.sum_eq_iSup_of_mk_le_iSup hδ hδκ).trans hc
  calc
    (2 : Cardinal.{u}) ^ κ = (2 : Cardinal.{u}) ^ Cardinal.sum f := congrArg (fun a => (2:Cardinal.{u}) ^ a) hs.symm
    _ = Cardinal.prod (fun i => (2 : Cardinal.{u}) ^ f i) := Cardinal.power_sum _ _
    _ ≤ Cardinal.prod (fun _ : κ.ord.cof.out => κ) :=
      Cardinal.prod_le_prod _ _ (fun i => (hStrong.isStrongPrelimit (palette_below hfix (c i))).le)
    _ = κ ^ κ.ord.cof := by
      rw [Cardinal.prod_const,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out]

theorem graphcode_le_two_pow {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Cardinal.mk (GraphCode κ) ≤ 2 ^ κ := by
  let F (G : GraphCode κ) : Set (κ.out ⊕ (κ.out × κ.out)) := fun z =>
    match z with
    | .inl x => x ∈ G.verts
    | .inr (x,y) => ∃ p q : G.verts, p.val = x ∧ q.val = y ∧ G.graph.Adj p q
  have hf : Function.Injective F := by
    rintro ⟨V,G⟩ ⟨W,H⟩ he
    have hV : V = W := by
      ext x
      change Sum.inl x ∈ F ⟨V,G⟩ ↔ Sum.inl x ∈ F ⟨W,H⟩
      rw [he]
    subst W
    suffices hG : G = H by cases hG; rfl
    ext x y
    have hKey (L : SimpleGraph V) :
        Sum.inr (x.val,y.val) ∈ F ⟨V,L⟩ ↔ L.Adj x y := by
      constructor
      · rintro ⟨p,q,hp,hq,h⟩
        have hp' : p = x := Subtype.ext hp
        have hq' : q = y := Subtype.ext hq
        subst p
        subst q
        exact h
      · exact fun h => ⟨x,y,rfl,rfl,h⟩
    rw [← hKey G,← hKey H,he]
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  simp only [Cardinal.mk_set,Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_out,
    Cardinal.mul_eq_self hκ,Cardinal.add_eq_self hκ,le_refl]

theorem forest_upper {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : ForestCover κ (2 ^ κ) := by
  let F (X : ForestGuest κ) : GraphCode κ := X.val.val
  have hF : Function.Injective F := fun _ _ h => Subtype.ext (Subtype.ext h)
  exact ⟨Set.univ,(Cardinal.mk_univ).trans_le ((Cardinal.mk_le_of_injective hF).trans
    (graphcode_le_two_pow hκ)),fun G => ⟨G,Set.mem_univ _,SimpleGraph.Embedding.refl,
      fun _ => rfl,fun _ _ _ => rfl⟩⟩

theorem graph_upper {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : AllInternalCover κ (2 ^ κ) := by
  let F (X : CappedGraph κ) : GraphCode κ := X.val
  have hF : Function.Injective F := fun _ _ h => Subtype.ext h
  exact ⟨Set.univ,(Cardinal.mk_univ).trans_le ((Cardinal.mk_le_of_injective hF).trans
    (graphcode_le_two_pow hκ)),fun G => ⟨G,Set.mem_univ _,SimpleGraph.Embedding.refl,
      fun _ => rfl,fun _ _ _ => rfl⟩⟩

def ForestNumber (κ : Cardinal.{u}) : Cardinal.{u} := sInf {q | ForestCover κ q}
def GraphNumber (κ : Cardinal.{u}) : Cardinal.{u} := sInf {q | AllInternalCover κ q}
def TestNumber (κ : Cardinal.{u}) : Cardinal.{u} := sInf {q | TestCover κ q}

theorem forest_attained {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : ForestCover κ (ForestNumber κ) :=
  csInf_mem (s := {q | ForestCover κ q}) ⟨2^κ,forest_upper hκ⟩

theorem graph_attained {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : AllInternalCover κ (GraphNumber κ) :=
  csInf_mem (s := {q | AllInternalCover κ q}) ⟨2^κ,graph_upper hκ⟩

theorem test_attained {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : TestCover κ (TestNumber κ) :=
  csInf_mem (s := {q | TestCover κ q}) ⟨2^κ,test_of_all (graph_upper hκ)⟩

/-- Proposition 17.6.1, uni:val:fixed, including the exact arbitrary-host
lower bound on size-κ radius-two trees. The forest mode requires induced
isometry and ambient valency; the graph and test modes use induced exact
ambient valency. -/
theorem uni_val_fixed {κ : Cardinal.{u}} (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ) :
    κ < ForestNumber κ ∧ κ < GraphNumber κ ∧
    (2 ^ κ.ord.cof < κ ^ κ.ord.cof →
      κ ^ κ.ord.cof ≤ ForestNumber κ ∧ κ ^ κ.ord.cof ≤ GraphNumber κ) ∧
    (κ.IsStrongLimit →
      ForestNumber κ = 2 ^ κ ∧ GraphNumber κ = 2 ^ κ ∧ TestNumber κ = 2 ^ κ) := by
  have f := test_of_forest (forest_attained hκ.aleph0_le)
  have g := test_of_all (graph_attained hκ.aleph0_le)
  refine ⟨outside_kappa hκ hfix f,outside_kappa hκ hfix g,
    fun hp => ⟨many_sequences hκ hfix hp f,many_sequences hκ hfix hp g⟩,?_⟩
  intro hSL
  have he := strong_limit_power hκ hfix hSL
  have hl : 2 ^ κ.ord.cof < κ ^ κ.ord.cof := (hSL.isStrongPrelimit hκ.cof_ord_lt).trans
    ((Cardinal.cantor κ).trans_eq he.symm)
  refine ⟨(csInf_le (s := {q | ForestCover κ q}) (OrderBot.bddBelow _) (forest_upper hκ.aleph0_le)).antisymm
    (he.symm.trans_le (many_sequences hκ hfix hl f)),
    (csInf_le (s := {q | AllInternalCover κ q}) (OrderBot.bddBelow _) (graph_upper hκ.aleph0_le)).antisymm
    (he.symm.trans_le (many_sequences hκ hfix hl g)),?_⟩
  exact (csInf_le (s := {q | TestCover κ q}) (OrderBot.bddBelow _) (test_of_all (graph_upper hκ.aleph0_le))).antisymm
    (he.symm.trans_le (many_sequences hκ hfix hl (test_attained hκ.aleph0_le)))


/-- At the strong-limit endpoint the exact number is unchanged even
if the hosts must themselves be size-κ radius-two trees or if the
embeddings must be isometric. -/
def SelfTestCover (κ q : Cardinal.{u}) (m : Bool) : Prop :=
  CofinalAt (fun (G H : TestGuest κ) => UnrootedValMode m G.val.val H.val.val) q

theorem self_test_exact {κ : Cardinal.{u}} (hκ : κ.IsSingular) (hfix : ℵ_ κ.ord = κ)
    (hSL : κ.IsStrongLimit) (m : Bool) (q : Cardinal.{u}) :
    SelfTestCover κ q m ↔ 2 ^ κ ≤ q := by
  constructor
  · intro hc
    have ht : TestCover κ q := cofinalAt_of_coding id (fun H : TestGuest κ => H.val.val)
      (fun _ _ ⟨f,hf,_⟩ => ⟨f,hf,fun he => Bool.noConfusion he⟩) q hc
    have ht' : TestNumber κ ≤ q := csInf_le (s := {q | TestCover κ q}) (OrderBot.bddBelow _) ht
    exact ((uni_val_fixed hκ hfix).2.2.2 hSL).2.2.symm.trans_le ht'
  · intro hq
    let F (X : TestGuest κ) : GraphCode κ := X.val.val
    have hF : Function.Injective F := fun _ _ h => Subtype.ext (Subtype.ext h)
    exact ⟨Set.univ,Cardinal.mk_univ.trans_le ((Cardinal.mk_le_of_injective hF).trans
      ((graphcode_le_two_pow hκ.aleph0_le).trans hq)),
      fun G => ⟨G,Set.mem_univ _,SimpleGraph.Embedding.refl,fun _ => rfl,fun _ _ _ => rfl⟩⟩

#print axioms star_forest
#print axioms star_radius
#print axioms star_size
#print axioms outside_kappa
#print axioms sequence_budget
#print axioms strong_limit_power
#print axioms uni_val_fixed
#print axioms self_test_exact
end
end IU.Root.FixedPoint
