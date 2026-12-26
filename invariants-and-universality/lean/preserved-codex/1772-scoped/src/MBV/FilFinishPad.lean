import MBV.FilFinishMatch

/-! Put the lifted host on the checked roster and isolate any unused positions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround SparseSpectrum
variable {P U : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- The same padded graph works for all capped guests. In particular,
the padding introduces no new neighbors of any assigned vertex. -/
theorem lift_matrix_one {l : Levels ρ} {L : Lifted P ρ U} (hr : ρ.IsSingular)
    (hu : LiftUniversal L l) :
    ∃ H : BooleanSimpleGraph B V, Capped l H ∧
      ∀ G, Capped l G → ∃ f, ValMapAt ⊤ G H f := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def U V).mp (L.small.trans_eq (mk_ord_toType _).symm)
  let push (g : U → B) := Function.extend e g (fun _ => ⊥)
  have on (g : U → B) (u : U) : push g (e u) = g u := e.injective.extend_apply _ _ u
  have off (g : U → B) {v : V} (hv : v ∉ range e) : push g v = ⊥ :=
    Function.extend_apply' _ _ _ hv
  have single {g : U → B} (hg : ∀ u w, u ≠ w → Disjoint (g u) (g w))
      (v z : V) (hn : v ≠ z) : Disjoint (push g v) (push g z) := by
    by_cases hv : v ∈ range e
    · obtain ⟨u,rfl⟩ := hv
      by_cases hz : z ∈ range e
      · obtain ⟨w,rfl⟩ := hz
        rw [on,on]
        exact hg _ _ (fun eq => hn (congrArg e eq))
      rw [off _ hz]
      exact disjoint_bot_right
    rw [off _ hv]
    exact disjoint_bot_left
  let bit := Function.extend e (fun u => push (L.graph.bit u)) (fun _ _ => (⊥ : B))
  have row (u : U) : bit (e u) = push (L.graph.bit u) := e.injective.extend_apply _ _ u
  have isolated {v : V} (hv : v ∉ range e) : bit v = fun _ => ⊥ :=
    Function.extend_apply' _ _ _ hv
  have embed (u w : U) : bit (e u) (e w) = L.graph.bit u w := by rw [row,on]
  have emptyCol (v : V) {z : V} (hz : z ∉ range e) : bit v z = ⊥ := by
    by_cases hv : v ∈ range e
    · obtain ⟨u,rfl⟩ := hv
      rw [row,off _ hz]
    rw [isolated hv]
  let H : BooleanSimpleGraph B V := by
    refine ⟨bit,?_,?_⟩
    · intro v z
      by_cases hv : v ∈ range e
      · obtain ⟨u,rfl⟩ := hv
        by_cases hz : z ∈ range e
        · obtain ⟨w,rfl⟩ := hz
          rw [embed,embed,L.graph.symm]
        rw [emptyCol _ hz,isolated hz]
      rw [isolated hv,emptyCol _ hv]
    intro v
    by_cases hv : v ∈ range e
    · obtain ⟨u,rfl⟩ := hv
      rw [embed,L.graph.loopless]
    rw [isolated hv]
  have short (u : U) : ShortMenu (L.val u) (H.bit (e u)) := by
    let p := ports (L.graph.bit u) (DeltaCount.Stage (L.val u))
    refine ⟨fun i => push (p.atSlot i),fun i => single (p.single i),?_⟩
    intro y
    change (⨆ i, push (p.atSlot i) y) = bit (e u) y
    by_cases hy : y ∈ range e
    · obtain ⟨w,rfl⟩ := hy
      simp only [on,embed]
      rw [p.exactList,L.bound,top_inf_eq]
    rw [emptyCol _ hy]
    exact bot_unique (iSup_le fun i => (off (p.atSlot i) hy).le)
  have bound (u : U) : upperDegree (H.bit (e u)) (DeltaCount.Stage (L.val u)) = ⊤ := by
    obtain ⟨g,hg,heq⟩ := short u
    exact top_unique (le_iSup
      (fun a : LocalList (H.bit (e u)) (DeltaCount.Stage (L.val u)) => a.piece)
      ⟨⊤,g,hg,fun y => inf_le_right.trans_eq (heq y).symm⟩)
  refine ⟨H,?_,?_⟩
  · apply (capped_iff l H).mpr
    intro v p
    by_cases hv : v ∈ range e
    · obtain ⟨u,rfl⟩ := hv
      obtain ⟨g,hg,heq⟩ := short u
      exact ⟨p,le_rfl,L.val u,L.below u,g,hg,fun y => inf_le_right.trans_eq (heq y).symm⟩
    refine ⟨p,le_rfl,0,hr.pos,fun _ _ => ⊥,fun _ _ _ _ => disjoint_bot_left,?_⟩
    intro y
    exact (inf_le_right.trans_eq (congrFun (isolated hv) y)).trans bot_le
  intro G hG
  obtain ⟨f,⟨total,unique⟩,inj,signs,degree⟩ := hu G hG
  refine ⟨fun x => push (f x),⟨?_,?_,?_,?_⟩,?_⟩
  · intro x
    apply (total x).ge.trans
    exact iSup_le fun u => le_iSup_of_le (e u) (on _ u).ge
  · intro x v z hn
    rw [top_inf_eq]
    exact bot_unique (disjoint_iff_inf_le.mp (single (unique x) v z hn))
  · intro x y v hn
    rw [top_inf_eq]
    by_cases hv : v ∈ range e
    · obtain ⟨u,rfl⟩ := hv
      rw [on,on]
      exact bot_unique (disjoint_iff_inf_le.mp (inj x y u hn))
    rw [off _ hv,bot_inf_eq]
  · intro x y v z
    rw [top_inf_eq]
    by_cases hv : v ∈ range e
    · obtain ⟨u,rfl⟩ := hv
      by_cases hz : z ∈ range e
      · obtain ⟨w,rfl⟩ := hz
        rw [on,on,signs]
        exact congrArg (f x u ⊓ f y w ⊓ ·) (embed u w).symm
      rw [off _ hz,inf_bot_eq,bot_inf_eq,bot_inf_eq]
    rw [off _ hv,bot_inf_eq,bot_inf_eq,bot_inf_eq]
  · intro x v
    change ReverseNeighbors (⊤ ⊓ push (f x) v) G H x v
    rw [top_inf_eq]
    by_cases hv : v ∈ range e
    · obtain ⟨u,rfl⟩ := hv
      rw [on]
      exact reverse_of_degreePart (degree x u) (bound u)
    rw [off _ hv]
    exact ⟨fun _ _ => ⊥,fun _ => inf_le_left.trans bot_le,
      fun _ _ _ _ => by rw [bot_inf_eq,bot_inf_eq],fun _ _ _ _ => by rw [bot_inf_eq,bot_inf_eq]⟩

#check lift_matrix_one
#print axioms lift_matrix_one
end MixedBV
end
