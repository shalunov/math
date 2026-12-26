import IU1083Ranks

/-! Separation on pairs, applied to the product order, the dense test for
the other coordinate, the union name, and the diagonal. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing ZFSet Represented
variable {M X Y : Z} {n : ℕ}

theorem Represented.pairs {p : Z → Env (n+2) → Prop} (h : Represented p) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e → ∀ X ∈ M, ∀ Y ∈ M,
      pairSep (fun x y => p M (Fin.cons x (Fin.cons y e))) X Y ∈ M := by
  have k : Represented (fun M (a : Env (n+1)) => ∃ y ∈ M, ∃ x ∈ M,
      a 0 = pair x y ∧ p M (Fin.cons x (Fin.cons y (Fin.tail a)))) := by
    apply Represented.some
    apply Represented.some
    apply both
    · apply pairEq
    apply sub h
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨0,fun _ => rfl⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ⟨Fin.succ 0,fun _ => rfl⟩
      | succ i => exact ⟨i.succ.succ.succ,fun _ => rfl⟩
  filter_upwards [basic,ground,k.sep] with M b g s e he X hx Y hy
  have t := s e he _ (g.prod hx hy)
  simp only [Fin.cons_zero,Fin.tail_cons] at t
  convert t using 1
  apply ZFSet.ext
  intro z
  rw [mem_pairSep,mem_sep]
  constructor
  · rintro ⟨x,hx',y,hy',rfl,j⟩
    exact ⟨pair_mem_prod.mpr ⟨hx',hy'⟩,y,b.trans.mem_trans hy' hy,
      x,b.trans.mem_trans hx' hx,rfl,j⟩
  · rintro ⟨a,y,_,x,_,rfl,j⟩
    exact ⟨x,(pair_mem_prod.mp a).1,y,(pair_mem_prod.mp a).2,rfl,j⟩

theorem square_mem : ∀ᶠ M in finiteZFC, words ∈ M → order ∈ M → squareOrder ∈ M := by
  have h : Represented (fun M (e : Env 4) => ∃ a ∈ M, ∃ b ∈ M, ∃ s ∈ M, ∃ t ∈ e 2,
      e 0 = pair a b ∧ e 1 = pair s t ∧ pair a s ∈ e 3 ∧ pair b t ∈ e 3) := by
    apply Represented.some
    apply Represented.some
    apply Represented.some
    apply existsIn
    apply both
    · apply pairEq
    apply both
    · apply pairEq
    apply both <;> apply pairMem
  filter_upwards [basic,ground,h.pairs] with M b g k hw ho
  have hs : square ∈ M := g.prod hw hw
  have l := k _ ((nilIn.push ho).push hw) _ hs _ hs
  convert l using 1
  apply ZFSet.ext
  intro z
  rw [squareOrder,mem_pairSep,mem_pairSep]
  constructor
  · rintro ⟨_,hx,_,hy,rfl,a,d,s,t,ht,rfl,rfl,u,v⟩
    obtain ⟨ha,hd⟩ := components b.trans hs hx
    exact ⟨_,hx,_,hy,rfl,a,ha,d,hd,s,(components b.trans hs hy).1,t,ht,rfl,rfl,u,v⟩
  · rintro ⟨_,hx,_,hy,rfl,a,_,d,_,s,_,t,ht,rfl,rfl,u,v⟩
    exact ⟨_,hx,_,hy,rfl,a,d,s,t,ht,rfl,rfl,u,v⟩

theorem test_mem : ∀ᶠ M in finiteZFC, words ∈ M → order ∈ M → ∀ T ∈ M, test T ∈ M := by
  have h : Represented (fun _ (e : Env 5) =>
      (∃ q ∈ e 2, pair (e 0) q ∈ e 3 ∧ pair (e 1) q ∈ e 4) ∨
      ¬ ∃ u ∈ e 2, ∃ v ∈ e 2, pair u (e 0) ∈ e 3 ∧ pair v (e 1) ∈ e 3 ∧
        ∃ q ∈ e 2, pair u q ∈ e 3 ∧ pair v q ∈ e 4) := by
    apply either
    · apply existsIn
      apply both <;> apply pairMem
    apply no
    apply existsIn
    apply existsIn
    apply both
    · apply pairMem
    apply both
    · apply pairMem
    apply existsIn
    apply both <;> apply pairMem
  filter_upwards [h.pairs] with M k hw ho T ht
  exact k _ (((nilIn.push ht).push ho).push hw) _ hw _ hw

theorem flatten_mem : ∀ᶠ M in finiteZFC, ∀ C ∈ M, ∀ O ∈ M, ∀ τ ∈ M,
    unionName C O τ ∈ M := by
  have h : Represented (fun _ (e : Env 6) => ∃ v ∈ e 2, ∃ q ∈ e 3, ∃ r ∈ e 3,
      pair v q ∈ e 4 ∧ pair (e 0) r ∈ v ∧ pair (e 1) q ∈ e 5 ∧ pair (e 1) r ∈ e 5) := by
    apply existsIn
    apply existsIn
    apply existsIn
    apply both
    · apply pairMem
    apply both
    · apply pairMem
    apply both <;> apply pairMem
  filter_upwards [ground,h.pairs] with M g k C hc O ho τ ht
  have u := child_mem ht g
  exact k _ ((((nilIn.push ho).push ht).push hc).push u)
    _ (child_mem (g.sUnion u) g) _ hc

theorem graph_id : ∀ᶠ M in finiteZFC, graph nat ∈ M := by
  filter_upwards [basic,(equal (n := 2) 0 1).pairs] with M b k
  convert k _ nilIn _ b.infinity _ b.infinity using 1
  apply ZFSet.ext
  intro z
  rw [graph,mem_range,mem_pairSep]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,nat_omega i,_,nat_omega i,rfl,rfl⟩
  · rintro ⟨x,hx,y,_,rfl,e⟩
    change x = y at e
    rw [omega_eq_nat_range] at hx
    obtain ⟨n,rfl⟩ := mem_range.mp hx
    exact ⟨n,by rw [e]⟩

theorem diag_mem : ∀ᶠ M in finiteZFC, ∀ A ∈ M, diagonal A ∈ M := by
  have h : Represented (fun _ (e : Env 2) => ∃ x ∈ e 1, e 0 = pair x x) := by
    apply existsIn
    apply pairEq
  filter_upwards [graph_id,h.sep] with M g k A ha
  exact k _ (nilIn.push ha) _ g

theorem insert_mem (g : GroundBase M) {x : Z} (hx : x ∈ M) (h : X ∈ M) :
    insert x X ∈ M := by
  convert g.union (g.singleton hx) h using 1
  ext z
  rw [mem_insert_iff,mem_union,mem_singleton]

end IU1083.FO
