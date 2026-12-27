import IU4102PairMerge
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}

theorem TypedRoster.fits (hf : TypedRoster w k f) : EntryFits w k f :=
  ⟨fun z => retype hf fun _ _ mx => (typed hf mx).2.1 z,
    fun ⟨j,jk⟩ => retype hf fun _ _ mx => (typed hf mx).2.2.1 j jk,
    fun li => retype hf fun _ _ mx => (typed hf mx).2.2.2 li⟩

theorem ChangeAt.elsewhere (raw : RawAddressData w a D) (ch : ChangeAt a D i S T)
    (ne : r ≠ i) (f : V) : val D r f ↔ val T r f := by
  refine ⟨fun v => (ch.2 r f).mpr ⟨(typed raw.family v).1,.inr ⟨ne,v⟩⟩,?_⟩
  intro v
  exact (((ch.2 r f).mp v).2.resolve_left fun h' => ne h'.1).2

theorem emptyMaskRow (H : ZF V) (hw : omega w) :
    ∃ S, (∀ i j : V, succ j i → EntryFits w i S) ∧ ∀ k x, val S k x → void x := by
  obtain ⟨z,_,zz⟩ := hw.1.1
  obtain ⟨S,gs,read⟩ := constantGraph (A := el w) (B := fun x => sub x w) H
    ⟨w,fun _ => Iff.rfl⟩ (show sub z w from fun x xz => (zz x xz).elim)
  exact ⟨S,fun _ j ji =>
    ⟨fun zi => (zi j (succMem ji)).elim,fun _ => gs,fun li => (li.2 ⟨j,ji⟩).elim⟩,
    fun k x kx => ((read k x).mp kx).2.symm ▸ zz⟩

def SilentRank (D i : V) : Prop := ∀ m n, ¬ LinkBit D i m n

theorem installSplit (H : ZF V) (hw : omega w) (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (raw : RawAddressData w a D) (roster : TypedRoster w k S) :
    ∃ T, RawAddressData w a T ∧ RawBelow D T k ∧ val T k S ∧ SilentRank T i ∧ SilentRank T j ∧
      ∀ b, b ≠ k → b ≠ i → b ≠ j → ∀ f, val D b f ↔ val T b f := by
  obtain ⟨Z,fit,no⟩ := emptyMaskRow H hw
  obtain ⟨D₁,h₁⟩ := changeAtExists H raw.family j Z
  have c₁ := (h₁ D₁).mpr rfl
  have u₁ := changeAtTyped raw (fit j i ij) c₁
  obtain ⟨D₂,h₂⟩ := changeAtExists H u₁.family i Z
  have c₂ := (h₂ D₂).mpr rfl
  have u₂ := changeAtTyped u₁ (fit i k ki) c₂
  obtain ⟨T,ht⟩ := changeAtExists H u₂.family k S
  have ct := (ht T).mpr rfl
  have ut := changeAtTyped u₂ roster.fits ct
  have keep (b : V) (bk : b ≠ k) (bi : b ≠ i) (bj : b ≠ j) (f : V) : val D b f ↔ val T b f :=
    (c₁.elsewhere raw bj f).trans ((c₂.elsewhere u₁ bi f).trans (ct.elsewhere u₂ bk f))
  have quiet (b : V) (v : b ∈ a → val T b Z) : SilentRank T b := by
    rintro m n ⟨x,⟨f,bf,mx⟩,nx⟩
    have eq := unique ut.family bf (v (typed ut.family bf).1)
    subst f
    exact no m x mx n nx
  have below (r t : V) (rt : r ∈ t) : t ≠ r := fun e => noSelfMem H r (e ▸ rt)
  refine ⟨T,ut,?_,(ct.2 k S).mpr ⟨ka,.inl ⟨rfl,rfl⟩⟩,quiet i ?_,quiet j ?_,keep⟩
  · intro b bk
    have bi := (ki b).mpr (.inl bk)
    exact keep b (below b k bk).symm (below b i bi).symm
      (below b j ((ij b).mpr (.inl bi))).symm
  · intro ia
    exact (ct.elsewhere u₂ (below k i (succMem ki)) Z).mp ((c₂.2 i Z).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩)
  · intro ja
    exact (ct.elsewhere u₂ (below k j ((ij k).mpr (.inl (succMem ki)))) Z).mp
      ((c₂.elsewhere u₁ (below i j (succMem ij)) Z).mp ((c₁.2 j Z).mpr ⟨ja,.inl ⟨rfl,rfl⟩⟩))


end IU4102.Native
