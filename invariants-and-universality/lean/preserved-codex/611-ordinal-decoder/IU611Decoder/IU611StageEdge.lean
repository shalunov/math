import IU611TruthReindex

/-! Bounded absoluteness of graph lookup on a transitive stage. No
closure of the stage under forming new ordered pairs is required. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

section
variable {ρ : Nat → M.obj} {A : M.obj → Prop} {i j k : Nat} {φ ψ : Formula}

omit z in
theorem iffStage : Holds M A ρ (F.iffP φ ψ) ↔ (Holds M A ρ φ ↔ Holds M A ρ ψ) := by
  rw [F.iffP,conjH,Holds,Holds]
  exact ⟨fun e => ⟨e.1,e.2⟩, fun e => ⟨e.mp,e.mpr⟩⟩

theorem pairStage (ha : M.isTrans a) (h : ∀ n, M.mem (ρ n) a) :
    Holds M (fun x => M.mem x a) ρ (F.pair i j k) ↔ ρ i = M.pair (ρ j) (ρ k) := by
  simp only [F.pair,Holds,iffStage,disjH,push]
  constructor
  · intro e
    apply z.ext
    intro x
    rw [z.pair_spec]
    constructor
    · exact fun hx => (e x (ha _ (h i) _ hx)).mp hx
    rintro (rfl|rfl)
    · exact (e _ (h j)).mpr (.inl rfl)
    exact (e _ (h k)).mpr (.inr rfl)
  intro e x _
  rw [e,z.pair_spec]

omit z in
theorem extend {x : M.obj} (h : ∀ n, M.mem (ρ n) a) (hx : M.mem x a) :
    ∀ n, M.mem (push x ρ n) a := by
  rintro (_|i)
  · exact hx
  exact h i

theorem opStage (ha : M.isTrans a) (h : ∀ n, M.mem (ρ n) a) :
    Holds M (fun x => M.mem x a) ρ (F.op i j k) ↔ ρ i = M.ordered (ρ j) (ρ k) := by
  rw [F.op,exH]
  constructor
  · rintro ⟨x,hx,l⟩
    rw [conjH,pairStage ha (extend h hx),exH] at l
    obtain ⟨l,y,hy,r⟩ := l
    rw [conjH,pairStage ha (extend (extend h hx) hy),
      pairStage ha (extend (extend h hx) hy)] at r
    simp only [push] at l r
    rw [r.2,l,r.1]
    rfl
  intro e
  have hx := ha _ (h i) _ (e.symm ▸ (show M.mem (M.singleton (ρ j))
    (M.ordered (ρ j) (ρ k)) from (z.pair_spec ..).mpr (.inl rfl)))
  have hy := ha _ (h i) _ (e.symm ▸ (show M.mem (M.pair (ρ j) (ρ k))
    (M.ordered (ρ j) (ρ k)) from (z.pair_spec ..).mpr (.inr rfl)))
  refine ⟨_,hx,conjH.mpr ⟨(pairStage ha (extend h hx)).mpr rfl,exH.mpr ⟨_,hy,?_⟩⟩⟩
  rw [conjH,pairStage ha (extend (extend h hx) hy),pairStage ha (extend (extend h hx) hy)]
  exact ⟨rfl,e⟩

theorem edgeStage (ha : M.isTrans a) (h : ∀ n, M.mem (ρ n) a) :
    Holds M (fun x => M.mem x a) ρ (F.edge i j k) ↔ M.atPair (ρ i) (ρ j) (ρ k) := by
  rw [F.edge,exH]
  constructor
  · rintro ⟨x,hx,l⟩
    rw [conjH,opStage ha (extend h hx),Holds] at l
    simp only [push] at l
    obtain ⟨rfl,k⟩ := l
    exact k
  intro e
  have hx := ha _ (h i) _ e
  exact ⟨_,hx,conjH.mpr ⟨(opStage ha (extend h hx)).mpr rfl,e⟩⟩

end

theorem stageComponents (ha : M.isTrans a) (hg : M.mem g a) (e : M.atPair g x y) :
    M.mem x a ∧ M.mem y a := by
  have h := ha _ hg _ e
  have k := ha _ h _ ((z.pair_spec ..).mpr (.inr rfl))
  exact ⟨ha _ k _ ((z.pair_spec ..).mpr (.inl rfl)),ha _ k _ ((z.pair_spec ..).mpr (.inr rfl))⟩

theorem edgeTruth (ha : M.isTrans a) (hb : Stacks M a b) :
    ∃ t, Truth M a b t ∧ ∀ s, M.mem s b → (M.mem s t ↔
      M.atPair (stackView M s 0) (stackView M s 3) (stackView M s 1)) := by
  obtain ⟨t,h,k⟩ := satisfies hb (F.edge 0 3 1)
  refine ⟨_,⟨_,h⟩,fun s hs => (k s).trans ((and_iff_right hs).trans ?_)⟩
  exact edgeStage ha (fun n => (((hb _).mp hs).2 _ (numMem M n)).1)

end IU611.L
