import IU4102ExtendRule
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}

def ExtendRow (w a L W u U i S f : V) : Prop :=
  (i ∈ u ∧ val U i f) ∨
    (i ∉ u ∧ ∀ k l, val f k l ↔ k ∈ w ∧ NextSlot w a L W i S k l)

def extendRowF (w a L W u U i S f : Nat) : F :=
  alt (both (.mem i u) (valF U i f)) (both (.imp (.mem i u) .bot)
    (.all (.all (iffF (valF (f+2) 1 0) (both (.mem 1 (w+2))
      (nextSlotF (w+2) (a+2) (L+2) (W+2) (i+2) (S+2) 1 0))))))

theorem extendRowS (s : Nat → V) (w a L W u U i S f : Nat) :
    sat (extendRowF w a L W u U i S f) s ↔
      ExtendRow (s w) (s a) (s L) (s W) (s u) (s U) (s i) (s S) (s f) := by
  simp only [extendRowF,ExtendRow,orS,andS,sat,valS,iffS,nextSlotS,Not,push]

variable (trees : AddressTrees w a L W)
include trees

theorem AddressTrees.uniqueNext (H : ZF V) (bank : SlotBank w i S)
    (kl : NextSlot w a L W i S k l) (kt : NextSlot w a L W i S k t) : l = t := by
  obtain ⟨_,p,d,kd,ld⟩ := kl
  obtain ⟨_,q,e,ke,te⟩ := kt
  have eq := trees.digitEq kd ke
  subst e
  apply trees.fibreUnique H _ ld te
  intro r n
  by_cases rn : r ∈ i ∧ n ∈ w
  · obtain ⟨m,mn⟩ := bank.ontoAt rn.1 rn.2
    exact (trees.parentMoveLaw H bank p mn).symm.trans (trees.parentMoveLaw H bank q mn)
  exact iff_of_false (fun ln => rn ⟨(trees.parentType ln).1,(trees.parentType ln).2.1⟩)
    (fun tn => rn ⟨(trees.parentType tn).1,(trees.parentType tn).2.1⟩)

theorem AddressTrees.uniquePrev (H : ZF V) (bank : SlotBank w i S)
    (kl : NextSlot w a L W i S k l) (tl : NextSlot w a L W i S t l) : k = t := by
  obtain ⟨_,p,d,kd,ld⟩ := kl
  obtain ⟨_,q,e,te,le'⟩ := tl
  have eq := trees.digitEq ld le'
  subst e
  apply trees.fibreUnique H _ kd te
  intro r m
  by_cases rm : r ∈ i ∧ m ∈ w
  · obtain ⟨n,mn⟩ := bank.defined rm.1 rm.2
    exact (trees.parentMoveLaw H bank p mn).trans (trees.parentMoveLaw H bank q mn).symm
  exact iff_of_false (fun km => rm ⟨(trees.parentType km).1,(trees.parentType km).2.1⟩)
    (fun tm => rm ⟨(trees.parentType tm).1,(trees.parentType tm).2.1⟩)

theorem AddressTrees.nextPermutation (H : ZF V)
    (old : SlotBank w u U) (bank : SlotBank w i S) :
    ∃ f, SlotPermutation w f ∧ ∀ g, SlotPermutation w g → (ExtendRow w a L W u U i S g ↔ g = f) := by
  by_cases iu : i ∈ u
  · obtain ⟨f,vf⟩ := total old.family iu
    exact ⟨f,(typed old.family vf).2,fun _ _ =>
      ⟨fun s => unique old.family (s.resolve_right fun h' => h'.1 iu).2 vf,
        fun eq => .inl ⟨iu,eq.symm ▸ vf⟩⟩⟩
  obtain ⟨f,gf,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (NextSlot w a L W i S) (nextSlotF 2 3 4 5 6 7 1 0) (push w (push a (push L (push W (push i (fun _ => S))))))
    (by intros; simp only [nextSlotS,push]) (by
      intro k kw
      obtain ⟨l,kl⟩ := trees.nextSlot H bank kw
      exact ⟨l,kl.1,fun t =>
        ⟨fun kt => trees.uniqueNext H bank kt kl,fun e => e.symm ▸ kl⟩⟩)
  refine ⟨f,⟨gf,?_,?_⟩,fun g gg => ⟨?_,fun e => .inr ⟨iu,e.symm ▸ read⟩⟩⟩
  · intro k t l kl tl
    exact trees.uniquePrev H bank ((read k l).mp kl).2 ((read t l).mp tl).2
  · intro l lw
    obtain ⟨k,kw,kl⟩ := trees.prevSlot H bank lw
    exact ⟨k,(read k l).mpr ⟨kw,kl⟩⟩
  · intro test
    have rule := (test.resolve_left fun h' => iu h'.1).2
    exact graphValUnique H gg.1 gf fun k l => (rule k l).trans (read k l).symm


end IU4102.Native
