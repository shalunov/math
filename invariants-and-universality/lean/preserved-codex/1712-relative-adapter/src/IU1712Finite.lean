import IU1712Formula
/-! Finite certificates in the transitive extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet

structure FiniteFrame (N : ZFSet.{u}) : Prop extends Frame N where
  empty : (∅ : ZFSet) ∈ N
  add : ∀ {x y : ZFSet}, x ∈ N → y ∈ N → insert x y ∈ N

variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  (hM : ModelsGround S.M) (hG : Generic S.forcing G)

include hM hG in
theorem finiteFrame (ho : omega ∈ extension S.forcing G) :
    FiniteFrame (extension S.forcing G) := by
  let B := (hM.checkFragment S.forcing).toGroundBase
  refine ⟨extensionFrame hM hG,extension_transitive _ _ ho omega_zero,?_⟩
  intro x y hx hy
  obtain ⟨a,ha,ha',rfl⟩ := (mem_extension _ _ _).mp hx
  obtain ⟨b,hb,hb',rfl⟩ := (mem_extension _ _ _).mp hy
  obtain ⟨p,hp⟩ := hG.nonempty
  have hm : p.val ∈ S.M := S.down S.carrier_mem p.property
  let c := pair a p.val
  refine (mem_extension _ _ _).mpr ⟨{c} ∪ b,B.union (B.singleton (B.pair ha hm)) hb,?_,?_⟩
  · rw [hereditaryName_iff]
    intro e he
    rcases mem_union.mp he with h|h
    · exact ⟨a,p,mem_singleton.mp h,ha'⟩
    · exact (hereditaryName_iff _ _).mp hb' e h
  · apply ZFSet.ext
    intro z
    rw [mem_insert_iff,mem_val,mem_val]
    constructor
    · rintro (rfl|⟨w,q,k,hq,rfl⟩)
      · exact ⟨a,p,mem_union.mpr (.inl (mem_singleton.mpr rfl)),hp,rfl⟩
      · exact ⟨w,q,mem_union.mpr (.inr k),hq,rfl⟩
    · rintro ⟨w,q,k,hq,rfl⟩
      rcases mem_union.mp k with he|he
      · have h := (pair_inj.mp (mem_singleton.mp he)).1
        exact .inl (congrArg (val S.forcing G) h)
      · exact .inr ⟨w,q,he,hq,rfl⟩

def von (n : ℕ) : ZFSet.{u} := ZFSet.mk (PSet.ofNat n)
theorem von_succ (n : ℕ) : von.{u} (n+1) = insert (von n) (von n) := rfl
theorem von_mem (n : ℕ) : von.{u} n ∈ omega :=
  ⟨⟨n⟩,PSet.Equiv.rfl⟩
theorem omega_cases {x : ZFSet.{u}} (h : x ∈ omega) : ∃ n, x = von n := by
  revert h
  refine Quotient.inductionOn x fun a h => ?_
  obtain ⟨i,hi⟩ := (mk_mem_iff (x := a) (y := PSet.omega)).mp h
  exact ⟨i.down,ZFSet.sound hi⟩

variable {N V D x y z n : ZFSet.{u}}

theorem von_subset {i : ZFSet.{u}} {k : ℕ} (hi : i ∈ von k) : i ⊆ von k := by
  induction k with
  | zero => exact (notMem_empty _ hi).elim
  | succ k ih =>
    rw [von_succ] at hi ⊢
    rcases mem_insert_iff.mp hi with rfl|h
    · exact fun _ hz => mem_insert_of_mem _ hz
    · exact fun _ hz => mem_insert_of_mem _ (ih h hz)

theorem FiniteFrame.nat (B : FiniteFrame N) (k : ℕ) : von k ∈ N := by
  induction k with
  | zero => exact B.empty
  | succ k ih => exact B.add ih ih

/-- The recursion uses at most n edges. This relation does not quantify
over paths outside the model. -/
def Near (N D x : ZFSet.{u}) : ℕ → ZFSet.{u} → Prop
  | 0, y => y = x
  | k+1, y => Near N D x k y ∨ ∃ t ∈ N, Near N D x k t ∧ pair t y ∈ D

theorem Near.refl (N D x : ZFSet.{u}) (k : ℕ) : Near N D x k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact Or.inl ih

theorem Steps.sound (B : FiniteFrame N) (hy : y ∈ N) (k : ℕ) (h : Steps N D (von (k+1)) x y) :
    Near N D x k y := by
  induction k generalizing y with
  | zero =>
    obtain ⟨W,_,⟨i,hi,ip⟩,a⟩ := h
    have hi0 : i = von 0 := (mem_insert_iff.mp hi).resolve_right (notMem_empty _)
    rcases a i (B.down (B.nat _) hi) y hy ip with e|⟨j,hj,_⟩
    · exact e
    · rw [hi0] at hj
      exact (notMem_empty _ hj).elim
  | succ k ih =>
    obtain ⟨W,hw,⟨i,hi,ip⟩,a⟩ := h
    have cut : ∀ t ∈ N, ∀ j ∈ von (k+1), pair j t ∈ W → Near N D x k t :=
      fun t ht j hj jt => ih ht ⟨W,hw,⟨j,hj,jt⟩,a⟩
    rw [Near]
    rw [von_succ] at hi
    rcases mem_insert_iff.mp hi with rfl|h'
    · rcases a _ (B.nat _) y hy ip with e|⟨j,hj,t,ht,jt,edge⟩
      · subst y
        exact Or.inl (Near.refl _ _ _ _)
      · exact Or.inr ⟨t,ht,cut _ ht j hj jt,edge⟩
    · exact Or.inl (cut _ hy i h' ip)

theorem Near.complete (B : FiniteFrame N) (hx : x ∈ N) (hy : y ∈ N) (k : ℕ)
    (h : Near N D x k y) : Steps N D (von (k+1)) x y := by
  induction k generalizing y with
  | zero =>
    change y = x at h
    subst y
    refine ⟨insert (pair (von 0) x) ∅,B.add (B.pairs (B.nat _) hx) B.empty,
      ⟨_,mem_insert (von 0) (von 0),mem_insert _ _⟩,?_⟩
    intro i _ z _ hz
    exact Or.inl (pair_inj.mp ((mem_insert_iff.mp hz).resolve_right (notMem_empty _))).2
  | succ k ih =>
    rw [Near] at h
    have step : ∃ t ∈ N, Near N D x k t ∧ (y = x ∨ pair t y ∈ D ∨ t = y) := by
      rcases h with h|⟨t,ht,e,d⟩
      · exact ⟨y,hy,h,.inr (.inr rfl)⟩
      · exact ⟨t,ht,e,.inr (.inl d)⟩
    obtain ⟨t,ht,p,link⟩ := step
    obtain ⟨W,hw,⟨j,hj,jt⟩,a⟩ := ih ht p
    let i := von.{u} (k+1)
    refine ⟨insert (pair i y) W,B.add (B.pairs (B.nat _) hy) hw,
      ⟨i,mem_insert i i,mem_insert _ _⟩,?_⟩
    intro l hl z hz lz
    rcases mem_insert_iff.mp lz with e|old
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      rcases link with e|edge|rfl
      · exact Or.inl e
      · exact Or.inr ⟨j,hj,t,ht,mem_insert_of_mem _ jt,edge⟩
      · rcases a j (B.down (B.nat _) hj) _ ht jt with e|⟨j',hj',w,hw',jw,edge⟩
        · exact Or.inl e
        · exact Or.inr ⟨j',von_subset hj hj',w,hw',mem_insert_of_mem _ jw,edge⟩
    · rcases a _ hl z hz old with e|⟨j',hj',w,hw',jw,edge⟩
      · exact Or.inl e
      · exact Or.inr ⟨j',hj',w,hw',mem_insert_of_mem _ jw,edge⟩

theorem steps_iff (B : FiniteFrame N) (hx : x ∈ N) (hy : y ∈ N) (k : ℕ) :
    Steps N D (von (k+1)) x y ↔ Near N D x k y :=
  ⟨Steps.sound B hy k,Near.complete B hx hy k⟩

end IU1712.Code
end
