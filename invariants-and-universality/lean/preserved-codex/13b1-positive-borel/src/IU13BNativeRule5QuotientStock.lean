import IU13BNativeRule5DeriveSigned

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- The successor level used in the short quotient really is the power of
the previous level, including when the ambient scope has a last ordinal. -/
theorem quotient_successor {δ H α : V.obj} (d : Inaccessible V δ)
    (h : levels V δ H) (ad : V.mem α δ) (Ambient : V.obj) :
    V.mem (V.app H (V.succ α)) (V.app H δ) ∧
    Scope.ScopedPower V Ambient (V.app H α) (V.app H (V.succ α)) := by
  have sa := inaccessible_succ_mem d ad
  refine ⟨(h.2 _ (at_top _ _) _).mpr ⟨_,sa,fun _ x => x⟩,?_⟩
  intro x _
  rw [h.2 _ (below_top sa) _]
  refine ⟨?_,fun s => ⟨_,at_top _ _,s⟩⟩
  rintro ⟨i,hi,s⟩
  rcases (V.mem_succ _ _).mp hi with lt|eq
  · exact fun _ u => h.mono d.1.1 (below_top ad) lt _ (s _ u)
  · exact eq ▸ s

/-- Exact separation of the representatives. A partial graph on τ with
values in A is a subset of τ × A, irrespective of the rank of E. -/
theorem quotient_stock {δ H τ α A : V.obj} (Ambient E : V.obj)
    (d : Inaccessible V δ) (h : levels V δ H)
    (td : V.mem τ δ) (ad : V.mem α δ) (ar : V.mem A (V.app H δ)) :
    ∃ P, V.mem P (V.app H δ) ∧ ∀ p, V.mem p P ↔
      Scope.Representative V Ambient V.empty V.one τ A α E p := by
  have kr := h.ordinals d.1.1 (at_top _ _) _ td
  have αr := h.ordinals d.1.1 (at_top _ _) _ ad
  obtain ⟨Pairs,pairs⟩ := V.cartesian τ A
  obtain ⟨All,all⟩ := V.cartesian (V.power Pairs) α
  have rr := limit_rank_product_object d h (rank_power_mem d h
    (limit_rank_product_object d h kr ar pairs)) αr all
  obtain ⟨P,r⟩ := V.cut All
    (push Ambient (push V.empty (push V.one (push τ (push A (push α (V.env E)))))))
    (fun q => Scope.Representative V (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 0))
    (by unfold Scope.Representative Scope.SeedMember Scope.TowerValue Scope.Support; sets16410)
  change ∀ p, V.mem p P ↔ V.mem p All ∧ Scope.Representative V Ambient V.empty V.one τ A α E p at r
  refine ⟨P,rank_subset_mem h rr (fun _ x => ((r _).mp x).1),fun p =>
    (r p).trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩⟩
  obtain ⟨f,_,a,aa,D,_,ds,fm,_,rfl⟩ := hp
  refine (all _).mpr ⟨f,a,(V.laws.power_spec _ _).mpr ?_,aa,rfl⟩
  intro z zf
  obtain ⟨i,id,rfl⟩ := fm.1 _ zf
  exact (pairs _).mpr ⟨i,_,ds _ id,(fm.2 _ id).1,rfl⟩

open IU13B1.Large.Emb

private def QuotientGraph (V : ZFCModel.{0}) (X f D A : V.obj) : Prop :=
  (∀ z, V.mem z X → V.mem z f → ∃ i, V.mem i X ∧ V.mem i D ∧
    ∃ y, V.mem y X ∧ V.mem y A ∧ DeriveOrdered V X z i y) ∧
  ∀ i, V.mem i X → V.mem i D → ∃ y, V.mem y X ∧ V.mem y A ∧ DeriveEdge V X f i y ∧
    ∀ t, V.mem t X → V.mem t A → DeriveEdge V X f i t → t = y

private theorem quotient_graph_adm (V : ZFCModel.{0}) :
    Adm V (fun X q => QuotientGraph V X (q 0) (q 1) (q 2)) := by
  have ord := derive_ordered_adm V 3 4 5 (by decide) (by decide) (by decide)
  have e1 := derive_edge_adm V 0 3 4 (by decide) (by decide) (by decide)
  have e2 := derive_edge_adm V 0 3 5 (by decide) (by decide) (by decide)
  have graph := ((Emb.member V 3 0).imp (((Emb.member V 4 1).and
    (((Emb.member V 5 2).and ord).some 5)).some 4)).all 3
  have unique := ((Emb.member V 5 2).imp (e2.imp (Emb.equal V 5 4))).all 5
  have total := ((Emb.member V 3 1).imp (((Emb.member V 4 2).and (e1.and unique)).some 4)).all 3
  exact graph.and total

private theorem quotient_graph_iff {X f D A : V.obj}
    (tr : V.isTrans X) (fx : V.mem f X) (dx : V.mem D X) (ax : V.mem A X) :
    QuotientGraph V X f D A ↔ V.Map f D A := by
  rw [← supportMap_iff]
  constructor
  · rintro ⟨g,t⟩
    constructor
    · intro z zf
      have zx := tr _ fx _ zf
      obtain ⟨i,ix,id,y,yx,ya,ord⟩ := g _ zx zf
      exact ⟨_,_,id,ya,(derive_ordered_iff tr zx ix yx).mp ord⟩
    · intro i id
      have ix := tr _ dx _ id
      obtain ⟨y,yx,ya,atY,u⟩ := t _ ix id
      exact ⟨_,ya,(derive_edge_iff tr fx ix yx).mp atY,fun b ba ab =>
        u b (tr _ ax _ ba) ba ((derive_edge_iff tr fx ix (tr _ ax _ ba)).mpr ab)⟩
  · rintro ⟨g,t⟩
    constructor
    · intro z zx zf
      obtain ⟨i,y,id,ya,ord⟩ := g _ zf
      exact ⟨_,tr _ dx _ id,id,_,tr _ ax _ ya,ya,
        (derive_ordered_iff tr zx (tr _ dx _ id) (tr _ ax _ ya)).mpr ord⟩
    · intro i ix id
      obtain ⟨y,ya,atY,u⟩ := t _ id
      exact ⟨_,tr _ ax _ ya,ya,(derive_edge_iff tr fx ix (tr _ ax _ ya)).mpr atY,
        fun b bx ba ab => u b ba ((derive_edge_iff tr fx ix bx).mp ab)⟩

/-- Transfer the partial graph with its actual domain, including
uniqueness at new target arguments. -/
theorem quotient_map_image {X Y j f D A : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (fx : V.mem f X) (dx : V.mem D X) (ax : V.mem A X) (fm : V.Map f D A) :
    V.Map (V.app j f) (V.app j D) (V.app j A) := by
  exact (quotient_graph_iff ty (e.1.2 _ fx).1 (e.1.2 _ dx).1 (e.1.2 _ ax).1).mp
    ((e.transfer3 (quotient_graph_adm V) fx dx ax).mp ((quotient_graph_iff tx fx dx ax).mpr fm))

theorem quotient_constant_image {X Y j f τ x : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (fx : V.mem f X) (kx : V.mem τ X) (xx : V.mem x X)
    (c : ∀ b, V.mem b τ → V.atPair f b x) :
    ∀ a, V.mem a (V.app j τ) → V.atPair (V.app j f) a (V.app j x) := by
  have adm : Adm V (fun X q => ∀ b, V.mem b X → V.mem b (q 1) → DeriveEdge V X (q 0) b (q 2)) :=
    ((Emb.member V 3 1).imp (derive_edge_adm V 0 3 2 (by decide) (by decide) (by decide))).all 3
  have target := (e.transfer3 adm fx kx xx).mp
    (fun b bx bk => (derive_edge_iff tx fx bx xx).mpr (c b bk))
  intro a ak
  have ay := ty _ (e.1.2 _ kx).1 _ ak
  exact (derive_edge_iff ty (e.1.2 _ fx).1 ay (e.1.2 _ xx).1).mp (target _ ay ak)

end IU13B1.RankClock.Rule5
