import IU13BNativeRule5DeriveSlices

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


/-- Internal model data for the two decoded sections. Both equations
refer to the same j and both scoped tests look up the same E. -/
def DerivedTowerSections (V : ZFCModel.{0}) (Scope τ α N L j E : V.obj) :=
  ∃ D Λ₂ E₁ E₂ M₁ M₂ J₁ J₂ Dec₁ Dec₂,
    V.Product τ τ D ∧ V.Product α α Λ₂ ∧
    V.mem D Scope ∧ V.mem Λ₂ Scope ∧ V.mem E₁ Scope ∧ V.mem E₂ Scope ∧
    V.mem M₁ Scope ∧ V.mem M₂ Scope ∧ V.mem J₁ Scope ∧ V.mem J₂ Scope ∧
    V.mem Dec₁ Scope ∧ V.mem Dec₂ Scope ∧
    V.Map E₁ (V.power τ) (V.power α) ∧ V.Map E₂ (V.power D) (V.power Λ₂) ∧
    (∀ B, V.sub B τ → ∀ x, V.mem x (V.app E₁ B) ↔ V.mem x α ∧ V.mem x (V.app j B)) ∧
    (∀ B, V.sub B D → ∀ x, V.mem x (V.app E₂ B) ↔ V.mem x Λ₂ ∧ V.mem x (V.app j B)) ∧
    V.Map J₁ α (V.app L V.one) ∧ V.Map J₂ Λ₂ (V.app L V.two) ∧
    V.Map Dec₁ (V.app N V.one) τ ∧ V.Map Dec₂ (V.app N V.two) D ∧
    V.Map M₁ (V.power τ) (V.power (V.app N V.one)) ∧
    V.Map M₂ (V.power D) (V.power (V.app N V.two)) ∧
    ScopedUnaryCoordinate V (V.app N V.one) τ V.empty Dec₁ ∧
    ScopedBinaryCoordinate V (V.app N V.two) D τ V.empty V.one Dec₂ ∧
    ScopedLiteralPullBank V Scope (V.app N V.one) (V.power τ) Dec₁ M₁ ∧
    ScopedLiteralPullBank V Scope (V.app N V.two) (V.power D) Dec₂ M₂ ∧
    (∀ a, V.mem a α → V.atPair (V.app J₁ a) V.empty a) ∧
    (∀ q, V.mem q Λ₂ → ∃ a b, V.mem a α ∧ V.mem b α ∧ q = V.ordered a b ∧
      V.atPair (V.app J₂ q) V.empty a ∧ V.atPair (V.app J₂ q) V.one b) ∧
    ScopedTowerSlice V Scope E V.one M₁ J₁ (V.power τ) α E₁ ∧
    ScopedTowerSlice V Scope E V.two M₂ J₂ (V.power D) Λ₂ E₂

theorem derive_tower_sections {δ H Scope X Y j τ α Wα N L Wr U I E : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Scope)
    (td : V.mem τ δ) (ad : V.mem α δ)
    (ha : Inaccessible V α) (wa : levels V α Wα)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (low : V.sub α (V.app j τ))
    (load : V.sub (V.app Wα α) Y)
    (nr : V.mem N (V.app H δ)) (lr : V.mem L (V.app H δ)) (er : V.mem E (V.app H δ))
    (nm : V.Map N V.omega Wr) (lm : V.Map L V.omega U)
    (ns : ∀ n, V.mem n V.omega → SupportStock V n τ (V.app N n))
    (ls : ∀ n, V.mem n V.omega → SupportStock V n α (V.app L n))
    (tower : ActualDerivedTower V N L j I E U) :
    DerivedTowerSections V Scope τ α N L j E := by
  have tr := h.trans d.1.1 (at_top _ _)
  have kr := h.ordinals d.1.1 (at_top _ _) _ td
  have ar := h.ordinals d.1.1 (at_top _ _) _ ad
  have zω := V.laws.infinity.1.1
  have w1 : V.mem V.one V.omega := V.laws.infinity.1.2 _ zω
  have w2 : V.mem V.two V.omega := V.laws.infinity.1.2 _ w1
  have N₁ := derived_edge_mem tr nr (nm.2 _ w1).2
  have N₂ := derived_edge_mem tr nr (nm.2 _ w2).2
  have L₁ := derived_edge_mem tr lr (lm.2 _ w1).2
  have L₂ := derived_edge_mem tr lr (lm.2 _ w2).2
  obtain ⟨D,dp⟩ := V.cartesian τ τ
  obtain ⟨Λ₂,lp⟩ := V.cartesian α α
  have dr := limit_rank_product_object d h kr kr dp
  have l₂r := limit_rank_product_object d h ar ar lp
  obtain ⟨E₁,e₁r,em₁,eread₁⟩ := derive_short_map d h e inc kr ar
  obtain ⟨E₂,e₂r,em₂,eread₂⟩ := derive_short_map d h e inc dr l₂r
  obtain ⟨Dec₁,u,read₁⟩ := make_unary_decoder (ns _ w1)
  obtain ⟨Dec₂,v,read₂⟩ := make_binary_decoder (ns _ w2) dp
  obtain ⟨J₁,jm₁,jread₁⟩ := make_unary_seeds (ls _ w1)
  obtain ⟨J₂,jm₂,jread₂⟩ := make_binary_seeds (ls _ w2) lp
  have jr₁ := rank_map_mem d h ar L₁ jm₁
  have jr₂ := rank_map_mem d h l₂r L₂ jm₂
  obtain ⟨M₁,mr₁,mm₁,pull₁,pr₁⟩ := derive_pull_bank d h incl N₁ kr u
  obtain ⟨M₂,mr₂,mm₂,pull₂,pr₂⟩ := derive_pull_bank d h incl N₂ dr v
  have orank := wa.ordinals ha.1.1 (at_top _ _)
  have za := orank _ (ha.1.1.1 _ ha.2.1 _ zω)
  have oa := orank _ (ha.1.1.1 _ ha.2.1 _ w1)
  have pair {a b : V.obj} (aa : V.mem a (V.app Wα α)) (ba : V.mem b (V.app Wα α)) :=
    rank_limit_closed_ordered wa ha.1.1 (inaccessible_no_last_rank ha) aa ba

  have dec₁ (B) (bs : V.sub B τ) (x) (xa : V.mem x α) :
      V.mem (V.app J₁ x) (V.app j (V.app M₁ B)) ↔ V.mem x (V.app j B) := by
    rw [jread₁ _ xa]
    have p := (V.laws.power_spec _ _).mpr bs
    have one := pair za (orank _ xa)
    apply derive_unary_transfer e tx ty (inc _ kr)
      (inc _ (derived_edge_mem tr mr₁ (mm₁.2 _ p).2)) (inc _ (rank_subset_mem h kr bs))
      _ (low _ xa) (load _ (rank_pair_mem ha wa one one))
    intro y yt
    have ys := unary_in_stock (ns _ w1) yt
    rw [pr₁ _ bs _ ys,map_at u ((read₁ _ ys _ yt).mpr (unary_entry V y))]
  have dec₂ (B) (bs : V.sub B D) (q) (ql : V.mem q Λ₂) :
      V.mem (V.app J₂ q) (V.app j (V.app M₂ B)) ↔ V.mem q (V.app j B) := by
    obtain ⟨x,y,xa,ya,rfl⟩ := (lp _).mp ql
    rw [jread₂ _ _ xa ya]
    have p := (V.laws.power_spec _ _).mpr bs
    have one := pair za (orank _ xa)
    have two := pair oa (orank _ ya)
    apply derive_binary_transfer e tx ty (inc _ kr)
      (inc _ (derived_edge_mem tr mr₂ (mm₂.2 _ p).2)) (inc _ (rank_subset_mem h dr bs))
      _ (low _ xa) (low _ ya) (load _ (rank_pair_mem ha wa one two))
      (load _ (pair (orank _ xa) (orank _ ya)))
    intro a b ak bk
    have ab := binary_in_stock (ns _ w2) ak bk
    have prod := (dp _).mpr ⟨a,b,ak,bk,rfl⟩
    have hit := (read₂ _ ab _ prod).mpr ⟨a,ak,b,bk,rfl,binary_entries V a b⟩
    rw [pr₂ _ bs _ ab,map_at v hit]
  refine ⟨D,Λ₂,E₁,E₂,M₁,M₂,J₁,J₂,Dec₁,Dec₂,dp,lp,incl _ dr,incl _ l₂r,incl _ e₁r,incl _ e₂r,
    incl _ mr₁,incl _ mr₂,incl _ jr₁,incl _ jr₂,incl _ (rank_map_mem d h N₁ kr u),
    incl _ (rank_map_mem d h N₂ dr v),em₁,em₂,eread₁,eread₂,jm₁,jm₂,u,v,mm₁,mm₂,
    read₁,read₂,pull₁,pull₂,?_,?_,
    derive_short_slice d h incl nm w1 tower er mr₁ jr₁ mm₁ jm₁ dec₁ e₁r em₁ eread₁,
    derive_short_slice d h incl nm w2 tower er mr₂ jr₂ mm₂ jm₂ dec₂ e₂r em₂ eread₂⟩
  · intro a aa
    rw [jread₁ _ aa]
    exact unary_entry _ _
  · intro q qq
    obtain ⟨a,b,aa,ba,rfl⟩ := (lp _).mp qq
    rw [jread₂ _ _ aa ba]
    exact ⟨a,b,aa,ba,rfl,binary_entries _ _ _⟩

end IU13B1.RankClock.Rule5
