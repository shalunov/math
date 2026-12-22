module
public import ValencyDiagonalCore

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.StrongReflection

noncomputable section

structure LocalCode (b : Cardinal.{u}) where
  code : GraphCode b

instance (b : Cardinal.{u}) : Preorder (LocalCode b) where
  le X Y := ∃ f : X.code.graph ↪g Y.code.graph, PreservesValency X.code.graph Y.code.graph f
  le_refl _ := ⟨SimpleGraph.Embedding.refl,fun _ => rfl⟩
  le_trans _ _ _ := fun ⟨f,hf⟩ ⟨g,hg⟩ => ⟨g.comp f,fun x => (hf x).trans (hg (f x))⟩

def localNumber (b : Cardinal.{u}) : Cardinal.{u} := Order.cof (LocalCode b)

section PlainFork
variable {I : Type u} {V P : I → Type u} (G : ∀ i,SimpleGraph (V i))

def forkRole : RootFork V P → ℕ
  | none => 0
  | some ⟨_, none⟩ => 1
  | some ⟨_, some (.inl _)⟩ => 2
  | some ⟨_, some (.inr _)⟩ => 3

def plainFork : SimpleGraph (RootFork V P) where
  Adj x y := (forkGraph G P).Adj x y ∧
     (forkRole x ≤ 1 ∨ forkRole y ≤ 1 ∨ (forkRole x = 2 ∧ forkRole y = 2))
  symm.symm := by
    intro x y h
    rcases h.2 with hh | hh | hh
    · exact ⟨h.1.symm,Or.inr (Or.inl hh)⟩
    · exact ⟨h.1.symm,Or.inl hh⟩
    · exact ⟨h.1.symm,Or.inr (Or.inr hh.symm)⟩
  loopless.irrefl := fun x h => h.1.ne rfl

theorem plainFork_le : plainFork (P := P) G ≤ forkGraph G P := fun _ _ h => h.1

def orig (i : I) (x : V i) : RootFork V P := some ⟨i,some (.inl x)⟩

theorem orig_ne_hub (i : I) (x : V i) : orig (P := P) i x ≠ hub V P i := by
  intro he
  have hh := congrArg (forkRole (V := V) (P := P)) he
  change (2:ℕ) = 1 at hh
  omega

def plainOriginal (i : I) : G i ↪g plainFork (P := P) G where
  toEmbedding := (intoForkOriginal G P i).toEmbedding
  map_rel_iff' := by
    intro x y
    change ((forkGraph G P).Adj (intoForkOriginal G P i x) (intoForkOriginal G P i y) ∧ _) ↔ _
    exact ⟨fun h => (intoForkOriginal G P i).map_adj_iff.mp h.1,
      fun h => ⟨(intoForkOriginal G P i).toHom.map_adj h,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩⟩

theorem plain_rootDegree : valency (plainFork (P := P) G) none = Cardinal.mk I := by
  have h : (plainFork (P := P) G).neighborSet none = (forkGraph G P).neighborSet none := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,Or.inl (Nat.zero_le 1)⟩⟩
  rw [valency,h,← valency,fork_root_valency]

theorem plain_hubDegree (i : I) :
    valency (plainFork (P := P) G) (hub V P i) = valency (forkGraph G P) (hub V P i) := by
  have h : (plainFork (P := P) G).neighborSet (hub V P i) =
      (forkGraph G P).neighborSet (hub V P i) := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,Or.inl (by exact le_rfl)⟩⟩
  rw [valency,valency,h]

theorem plain_hub_original (i : I) (x : V i) :
    (plainFork (P := P) G).Adj (hub V P i) (orig i x) :=
  ⟨fork_adj_hub_original G P i x,Or.inl le_rfl⟩

theorem plain_root_hub (i : I) :
    (plainFork (P := P) G).Adj none (hub V P i) :=
  ⟨fork_adj_root_hub G P i,Or.inl (Nat.zero_le 1)⟩

theorem plain_original_neighbors (i : I) (x : V i) (y : RootFork V P) :
    (plainFork (P := P) G).Adj (orig i x) y ↔
      y = hub V P i ∨ ∃ z, (G i).Adj x z ∧ y = orig i z := by
  constructor
  · intro h
    rcases y with (_|⟨j,(_|(z|p))⟩)
    · exact (Option.some_ne_none _ h.1).elim
    · obtain ⟨he,_⟩ := h.1
      change i = j at he
      subst j
      exact Or.inl rfl
    · obtain ⟨he,ha⟩ := h.1
      change i = j at he
      subst j
      exact Or.inr ⟨z,ha,rfl⟩
    · rcases h.2 with h' | h' | h'
      · exact (by decide : ¬ (2:ℕ) ≤ 1) h' |>.elim
      · exact (by decide : ¬ (3:ℕ) ≤ 1) h' |>.elim
      · exact (by decide : (3:ℕ) ≠ 2) h'.2 |>.elim
  · rintro (rfl|⟨z,hz,rfl⟩)
    · exact (plain_hub_original G i x).symm
    · exact (plainOriginal G i).toHom.map_adj hz

def markedStar (i : I) (x : V i) :
    Option ((G i).neighborSet x) ≃ (plainFork (P := P) G).neighborSet (orig i x) := by
  let f : Option ((G i).neighborSet x) → (plainFork (P := P) G).neighborSet (orig i x)
    | none => ⟨hub V P i,(plain_hub_original G i x).symm⟩
    | some z => ⟨orig i z.val,(plainOriginal G i).toHom.map_adj z.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (_|p) (_|q) h
    · rfl
    · exact ((orig_ne_hub i q.val) (congrArg Subtype.val h).symm).elim
    · exact ((orig_ne_hub i p.val) (congrArg Subtype.val h)).elim
    · exact congrArg some (Subtype.ext ((plainOriginal (P := P) G i).injective (congrArg Subtype.val h)))
  · intro y
    rcases (plain_original_neighbors G i x y.val).mp y.property with h | ⟨z,hz,h⟩
    · exact ⟨none,Subtype.ext h.symm⟩
    · exact ⟨some ⟨z,hz⟩,Subtype.ext h.symm⟩

theorem plain_original_valency (i : I) (x : V i) :
    valency (plainFork (P := P) G) (orig i x) = valency (G i) x + 1 :=
  (Cardinal.mk_congr (markedStar G i x)).symm.trans Cardinal.mk_option

end PlainFork

section Decode
variable {I : Type u} {V P : I → Type u} (G : ∀ i, SimpleGraph (V i))
variable {W : Type u} {H : SimpleGraph W}
  (f : plainFork (P := P) G ↪g H)
  (b : I → Cardinal.{u})
  (ha : ∀ i, valency H (f (hub V P i)) = b i)

def decoded (i : I) : G i ↪g rootDecode H (f none) (b i) :=
  intoRootDecode (G i) H (f.comp (plainOriginal G i)) (f none) (f (hub V P i)) (b i)
    (f.toHom.map_adj (plain_root_hub G i)) (ha i)
    (fun _ h => Option.some_ne_none _ (f.injective h))
    (fun x => f.toHom.map_adj (plain_hub_original G i x))

theorem decoded_local_valency (hv : PreservesValency (plainFork (P := P) G) H f) (i : I) :
    PreservesValency (G i) (rootDecode H (f none) (b i)) (decoded G f b ha i) := by
  intro x
  let g := decoded G f b ha i
  let R := rootDecode H (f none) (b i)
  have hg : ∀ y : R.neighborSet (g x), y.val.val.1 = f (hub V P i) := fun y =>
    (show f (hub V P i) = y.val.val.1 from y.property.1).symm
  have hL : valency (G i) x ≤ valency R (g x) :=
    Cardinal.mk_le_of_injective (g.mapNeighborSet x).injective
  by_cases hSmall : valency (G i) x < ℵ₀
  · have hm : valency (plainFork (P := P) G) (orig i x) < ℵ₀ := by
      rw [plain_original_valency]
      exact Cardinal.add_one_lt_of_lt le_rfl hSmall
    let : Finite ((plainFork (P := P) G).neighborSet (orig i x)) :=
      Cardinal.lt_aleph0_iff_finite.mp hm
    have hstar := fillsStar_of_finite _ H f.toHom f.injective hv (orig i x)
    have hs : Function.Surjective (g.mapNeighborSet x) := by
      intro y
      have hadj : H.Adj (f (orig i x)) y.val.val.2 := y.property.2
      have hset : f '' (plainFork (P := P) G).neighborSet (orig i x) = H.neighborSet (f (orig i x)) := hstar
      have hy : y.val.val.2 ∈ f '' (plainFork (P := P) G).neighborSet (orig i x) :=
        (Set.ext_iff.mp hset y.val.val.2).mpr hadj
      obtain ⟨z,hz,hy'⟩ := hy
      rcases (plain_original_neighbors G i x z).mp hz with rfl | ⟨t,ht,rfl⟩
      · have hp := y.val.property.2.2.1
        rw [hg y,← hy'] at hp
        exact (hp.ne rfl).elim
      · refine ⟨⟨t,ht⟩,Subtype.ext (Subtype.ext ?_)⟩
        exact Prod.ext (hg y).symm hy'
    exact Cardinal.mk_congr (Equiv.ofBijective (g.mapNeighborSet x) ⟨(g.mapNeighborSet x).injective,hs⟩)
  · have hBig : ℵ₀ ≤ valency (G i) x := le_of_not_gt hSmall
    let proj (y : R.neighborSet (g x)) : H.neighborSet (f (orig i x)) :=
      ⟨y.val.val.2,y.property.2⟩
    have hi : Function.Injective proj := by
      intro y z h
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ((hg y).trans (hg z).symm) (congrArg Subtype.val h)
    have hU : valency R (g x) ≤ valency H (f (orig i x)) := Cardinal.mk_le_of_injective hi
    have he : valency H (f (orig i x)) = valency (G i) x := calc
      _ = valency (plainFork (P := P) G) (orig i x) := (hv _).symm
      _ = valency (G i) x + 1 := plain_original_valency G i x
      _ = valency (G i) x := Cardinal.add_one_eq hBig
    exact hL.antisymm (hU.trans_eq he)

end Decode

section PackDecode
variable {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}

abbrev Family (b : I → Cardinal.{u}) := ∀ i, LocalCode (b i)

abbrev bare (X : Family b) := plainFork (P := Pad b) (fun i => (X i).code.graph)

def packed (s : Scales I κ b) (X : Family b) : PointedCode κ :=
  PointedCode.ofGraph (bare X) none (packedCard s (fun i => (X i).code)).le

def packedIso (s : Scales I κ b) (X : Family b) : bare X ≃g (packed s X).base.graph :=
  GraphCode.normalIso _ _

theorem packed_capped (s : Scales I κ b) (X : Family b) (x : (packed s X).base.verts) :
    valency (packed s X).base.graph x < κ := by
  let e := packedIso s X
  have hg : valency (bare X) (e.symm x) ≤
      valency (rawFork (fun i => (X i).code)) (e.symm x) :=
    Cardinal.mk_le_mk_of_subset (fun _ h => h.1)
  exact ((valency_iso e.symm x).trans_le hg).trans_lt
    ((valency_iso (packIso s (fun i => (X i).code)) _).trans_lt (packDegree s _ _))

def valencyRead (s : Scales I κ b) (Y : PointedCode κ) : Family b :=
  fun i => ⟨read s Y i⟩

theorem local_pack_lower (s : Scales I κ b) {X : Family b} {Y : PointedCode κ}
    (h : RootedValEmb (packed s X) Y) : X ≤ valencyRead s Y := by
  classical
  obtain ⟨f,hroot,hf⟩ := h
  let e := packedIso s X
  let F := f.comp e.toEmbedding
  let H := Y.base.graph
  have hv : PreservesValency (bare X) H F :=
    fun x => (valency_iso e x).trans (hf (e x))
  have hr : F none = Y.root := hroot
  have ha (i : I) : valency H (F (hub _ _ i)) = b i := by
    rw [← hv,plain_hubDegree]
    exact (fork_vertex_valency (fun j => (X j).code.graph) (Pad b) i none
      ((s.infinite i).trans_eq (Cardinal.mk_out _).symm)
      ((X i).code.cardVertsLe.trans_eq (Cardinal.mk_out _).symm)).trans (Cardinal.mk_out _)
  have hv0 (i : I) : valency H (F none) ≤ b i :=
    ((hv none).symm.trans (plain_rootDegree (fun j => (X j).code.graph))).trans_le (s.indexSmall i)
  intro i
  have hh : ∃ g : (X i).code.graph ↪g rootDecode H (F none) (b i),
      PreservesValency (X i).code.graph (rootDecode H (F none) (b i)) g :=
    ⟨decoded (fun j => (X j).code.graph) F b ha i,decoded_local_valency (fun j => (X j).code.graph) F b ha hv i⟩
  rw [hr] at hh
  obtain ⟨g,hg⟩ := hh
  have hi : valency H Y.root ≤ b i := hr ▸ hv0 i
  change ∃ g : (X i).code.graph ↪g (read s Y i).graph,
    PreservesValency (X i).code.graph (read s Y i).graph g
  unfold read
  rw [dite_eq_left hi]
  let iso := GraphCode.normalIso (rootDecode H Y.root (b i)) (mk_rootVertex_le H Y.root (b i) (s.infinite i) hi)
  exact ⟨iso.toEmbedding.comp g,fun x => (hg x).trans (valency_iso iso (g x))⟩

end PackDecode

def localPool {J : Type u} (b : Cardinal.{u}) (hb : ℵ₀ ≤ b) (G : J → LocalCode b)
    (hJ : Cardinal.mk J ≤ b) : LocalCode b :=
  ⟨ordinaryPool b hb (fun j => (G j).code) hJ⟩

theorem into_localPool {J : Type u} (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (G : J → LocalCode b) (hJ : Cardinal.mk J ≤ b) (j : J) : G j ≤ localPool b hb G hJ := by
  let H (j : J) := (G j).code.graph
  let iso := GraphCode.normalIso (sigmaGraph H)
    (mk_ordinaryPool b hb (fun i => (G i).code) hJ)
  exact ⟨iso.toEmbedding.comp (sigmaGraphIn H j),
    fun x => (sigmaGraphIn_valency H j x).trans (valency_iso iso _)⟩

theorem local_not_top (b : Cardinal.{u}) (hb : localNumber b ≠ 1) (U : LocalCode b) :
    ∃ G : LocalCode b, ¬ G ≤ U := by
  by_contra! hn
  exact hb (Order.cof_eq_one_iff.mpr ⟨U,hn⟩)

theorem local_product_diagonal {I : Type u} {κ : Cardinal.{u}} (b : I → Cardinal.{u})
    (hb : ∀ i, ℵ₀ ≤ b i) (hBad : ∀ d < κ, ∃ i, d < b i ∧ localNumber (b i) ≠ 1) :
    ¬ CofinalAt (fun (X Y : Family b) => X ≤ Y) κ := by
  classical
  rintro ⟨T,hT,hCov⟩
  obtain ⟨f⟩ : Nonempty (T ↪ κ.ord.ToType) :=
    (Cardinal.le_def T κ.ord.ToType).mp (hT.trans_eq (Cardinal.mk_ord_toType κ).symm)
  let cut i := {x : T // (Ordinal.ToType.toOrd (f x)).val < (b i).ord}
  let U : Family b := fun i =>
    localPool (b i) (hb i) (fun x : cut i => x.val.val i) (mk_catalogueCut_le f (b i))
  let X : Family b := fun i =>
    if h : localNumber (b i) ≠ 1 then Classical.choose (local_not_top (b i) h (U i)) else ⟨⟨∅,⊥⟩⟩
  obtain ⟨t,ht,htX⟩ := hCov X
  let x : T := ⟨t,ht⟩
  let a := (Ordinal.ToType.toOrd (f x)).val
  have ha : a.card < κ := Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (f x)).property
  obtain ⟨i,hi,hbi⟩ := hBad a.card ha
  have hcut : x ∈ {t : T | (Ordinal.ToType.toOrd (f t)).val < (b i).ord} :=
    Cardinal.lt_ord.mpr hi
  have hinto : t i ≤ U i :=
    into_localPool (b i) (hb i) (fun z : cut i => z.val.val i) (mk_catalogueCut_le f (b i)) ⟨x,hcut⟩
  have hle : X i ≤ U i := (htX i).trans hinto
  unfold X at hle
  rw [dite_eq_left hbi] at hle
  exact (local_not_top (b i) hbi (U i)).choose_spec hle

theorem bad_local_scales {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hbad : ∀ d < κ, ∃ b < κ, d < b ∧ localNumber b ≠ 1) :
    ∃ (I : Type u) (_hI : Nonempty I) (b : I → Cardinal.{u}),
      Scales I κ b ∧ (∀ d < κ, ∃ i, d < b i ∧ localNumber (b i) ≠ 1) := by
  let μ := κ.ord.cof
  have hμ : μ < κ := hκ.cof_ord_lt
  have hω : ℵ₀ < κ := hκ.aleph0_le.lt_of_ne
    (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hκ))
  obtain ⟨T,hT,hcard⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hcard
  let r (t : T) := (Ordinal.ToType.toOrd t.val).val
  have hr (t : T) : (r t).card < κ := Cardinal.lt_ord.mp (Ordinal.ToType.toOrd t.val).property
  let d (t : T) := max ℵ₀ (max μ (r t).card)
  have hd (t : T) : d t < κ := max_lt hω (max_lt hμ (hr t))
  choose b hb hdb hBad using fun t : T => hbad (d t) (hd t)
  have hCof (a : Cardinal.{u}) (ha : a < κ) : ∃ i : T, a < b i ∧ localNumber (b i) ≠ 1 := by
    let y : κ.ord.ToType := Ordinal.ToType.mk ⟨a.ord,Cardinal.ord_lt_ord.mpr ha⟩
    obtain ⟨z,hz,hy⟩ := hT y
    let i : T := ⟨z,hz⟩
    have hyr : a.ord ≤ r i := by
      have he : (Ordinal.ToType.toOrd y).val = a.ord :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
      rw [← he]
      exact Ordinal.ToType.mk.symm.monotone hy
    have hc : a ≤ (r i).card := Cardinal.ord_le.mp hyr
    exact ⟨i,(hc.trans ((le_max_right μ _).trans (le_max_right ℵ₀ _))).trans_lt (hdb i),hBad i⟩
  have hNon : Nonempty T := (hCof 0 hκ.pos).elim (fun i _ => ⟨i⟩)
  have hiSup : (⨆ t : T, b t) = κ := by
    apply le_antisymm (ciSup_le' fun i => (hb i).le)
    by_contra! hn
    obtain ⟨i,hi,_⟩ := hCof _ hn
    exact hi.not_ge (le_ciSup Cardinal.bddAbove_of_small i)
  exact ⟨T,hNon,b,⟨hκ.aleph0_le,fun i => (le_max_left _ _).trans (hdb i).le,hb,
    fun i => hcard.trans_le ((le_max_left μ (r i).card).trans ((le_max_right ℵ₀ _).trans (hdb i).le)),
    hiSup⟩,hCof⟩

theorem big_cover_to_local_product {I : Type u} [Nonempty I] {κ c : Cardinal.{u}}
    {b : I → Cardinal.{u}} (s : Scales I κ b) (hc : c ≤ κ)
    (h : ArbitraryValencyCover κ c) : CofinalAt (fun (X Y : Family b) => X ≤ Y) κ := by
  obtain ⟨F,hF,hCover⟩ := h
  let mark (z : Σ H : F,H.val.verts) : Family b := valencyRead s ⟨z.1.val,z.2⟩
  have hSize : Cardinal.mk (Σ H : F,H.val.verts) ≤ κ :=
    mk_ordinaryPool κ s.lambdaInfinite (fun H : F => H.val) (hF.trans hc)
  refine ⟨Set.range mark,Cardinal.mk_range_le.trans hSize,fun X => ?_⟩
  let G : CappedGraph κ := ⟨(packed s X).base,packed_capped s X⟩
  obtain ⟨H,hH,f,hf,_⟩ := hCover G
  let a : Σ H : F,H.val.verts := ⟨⟨H,hH⟩,f (packed s X).root⟩
  exact ⟨mark a,⟨a,rfl⟩,local_pack_lower s ⟨f,rfl,hf⟩⟩

theorem eventually_local_valency_one_of_cover {κ c : Cardinal.{u}} (hκ : κ.IsSingular) (hc : c ≤ κ)
    (h : ArbitraryValencyCover κ c) :
    ∃ d < κ, ∀ b, d ≤ b → b < κ → localNumber b = 1 := by
  by_contra! hn
  have hBad (d : Cardinal.{u}) (hd : d < κ) :=
    let ⟨b,hb,hbκ,hne⟩ := hn (Order.succ d) (hκ.isSuccLimit.succ_lt hd)
    (show ∃ b < κ, d < b ∧ localNumber b ≠ 1 from ⟨b,hbκ,(Order.lt_succ d).trans_le hb,hne⟩)
  obtain ⟨I,hI,b,s,hBad⟩ := bad_local_scales hκ hBad
  let := hI
  exact (local_product_diagonal b s.infinite hBad) (big_cover_to_local_product s hc h)

/-- Formulation in terms of an actual universal capped host. -/
theorem uni_val_strongreflection_of_host {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (H : CappedGraph κ)
    (h : ∀ G : CappedGraph κ, UnrootedValMode false G.val H.val) :
    ∃ d < κ, ∀ b, d ≤ b → b < κ → localNumber b = 1 := by
  apply eventually_local_valency_one_of_cover (c := 1) hκ
    ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hκ.aleph0_le)
  exact ⟨{H.val},(Cardinal.mk_singleton _).le,fun G => ⟨H.val,Set.mem_singleton _,h G⟩⟩

def GlobalCappedCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : CappedGraph κ) => UnrootedValMode false G.val H.val) q

def cappedValencyNumber (κ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | GlobalCappedCover κ q}

theorem cappedValency_at_number (κ : Cardinal.{u}) :
    GlobalCappedCover κ (cappedValencyNumber κ) := by
  change cappedValencyNumber κ ∈ {q | GlobalCappedCover κ q}
  refine csInf_mem ⟨Cardinal.mk (CappedGraph κ),Set.univ,le_of_eq Cardinal.mk_univ,fun G => ?_⟩
  exact ⟨G,Set.mem_univ _,SimpleGraph.Embedding.refl,fun _ => rfl,fun ho => Bool.noConfusion ho⟩

/-- Edition VIII, Lemma 17.5.1 (uni:val:strongreflection). If the
singular capped class has one valency-preserving induced universal,
then every sufficiently large smaller cardinal has an unrestricted
local exact-valency universal. In particular local degree b is allowed. -/
theorem uni_val_strongreflection {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (h : cappedValencyNumber κ = 1) :
    ∃ d < κ, ∀ b, d ≤ b → b < κ → localNumber b = 1 := by
  have hCover := cappedValency_at_number κ
  rw [h] at hCover
  obtain ⟨F,hF,hC⟩ := hCover
  apply eventually_local_valency_one_of_cover (c := 1) hκ
    ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hκ.aleph0_le)
  exact cofinalAt_of_coding id Subtype.val (fun _ _ hf => hf) _ ⟨F,hF,hC⟩


#print axioms decoded_local_valency
#print axioms local_pack_lower
#print axioms local_product_diagonal
#print axioms eventually_local_valency_one_of_cover
#print axioms uni_val_strongreflection

end
end IU.Root.StrongReflection
