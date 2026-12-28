import IU4102TwoTailTests
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p u v k i j l h V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D D₀ D₁ : V}
variable {c₃ c₄ c₀ c₁ p₂ p₀ q₂ q₀ e₂ e₀ p₃ p₁ q₃ q₁ e₃ e₁ S g : V}

theorem TwoMeetsBelow.complete (H : ZF V) (_ha : ord a)
    (chart : PhysicalChart w a I z o N X p) (g : RawChart w X V₀ V₁)
    (hl : ord l) (al : le a l) (hh : ord h) (ah : le a h) (hit : TwoMeetsBelow w a L W l h V₀ V₁ D D₀ D₁) :
    MeetsByIndex w a L W V₀ V₁ D D₀ D₁ := by
  have same {A Y T l : V} (hl : ord l) (al : le a l) (ax : A ∈ X) (mv : Reindexed w a L W T Y)
      (low : RawBelow Y A l) : Y = A := by
    obtain ⟨_,act⟩ := mv
    have raw := (chart.space _).mp ax
    apply graphValUnique H act.target.family raw.family
    intro i f
    by_cases ia : i ∈ a
    · exact low i (subOfLe hl al i ia) f
    exact iff_of_false (fun h => ia (typed act.target.family h).1)
      (fun h => ia (typed raw.family h).1)
  obtain ⟨s,Y,Z,A,B,ps,sa,sb,dy,dz,ya,zb⟩ := hit
  exact ⟨s,A,B,(typed g.1 sa).1,ps,sa,sb,
    same hl al (typed g.1 sa).2 dy ya ▸ dy,same hh ah (typed g.2 sb).2 dz zb ▸ dz⟩

/-- Reduce all three original tests to matching just the prefixes
through the active rows. For a completed match the new diagrams retain
those exact prefixes. The output tests refer to the original charts. -/
theorem twoPrepareTriangle (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ad : AD w)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S g p₄ p₅)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (jl : succ j l)
    (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (inj₀ : inj e₀) (inj₁ : inj e₁)
    (tu : RealTests w U₀) (tv : RealTests w U₁) (td : RealTests w D) :
    ∃ G₀ G₁ G₂, RealTests w G₀ ∧ RealTests w G₁ ∧ RealTests w G₂ ∧
      ∀ D₀ D₁ D₂, TwoMeetsBelow w a L W l j V₀ V₁ G₀ D₀ D₂ →
        TwoMeetsBelow w a L W l j V₂ V₃ G₁ D₁ D₂ →
        TwoMeetsBelow w a L W l l p₄ p₅ G₂ D₀ D₁ →
        ∃ Y₀ Y₁ Y₂, RawBelow D₀ Y₀ l ∧ RawBelow D₁ Y₁ l ∧ RawBelow D₂ Y₂ j ∧
          ReachesThree w a L W V₀ V₁ V₂ V₃ p₄ p₅ U₀ U₁ D Y₀ Y₁ Y₂ := by
  have hw := trees.nats
  have ha := trees.height
  have hl := succOrd (succOrd (succOrd (ordMember ha ka) ki) ij) jl
  have il := hl.1 _ (succMem jl) _ (succMem ij)
  have kl := hl.1 _ il _ (succMem ki)
  have prod := pair'.splice.product
  have hj := ordMember hl (succMem jl)
  have kj := hj.1 _ (succMem ij) _ (succMem ki)
  rcases compareOrd H hl ha with la|al
  · have ja : le j a := .inl (subOfLe ha la j (succMem jl))
    have a₀ := left.unequal hl kl il (succMem jl) hj kj (succMem ij) inj₀
    have a₁ := right'.unequal hl kl il (succMem jl) hj kj (succMem ij) inj₁
    have a₂ := (pair'.stable H hw num bank chart mask (ha.1 _ ka) (hl.1 _ kl)).unequal
    obtain ⟨G₀,t₀,left'⟩ := a₀.tailPreparation (L := L) (W := W) H hw ha ad num bank chart prod la ja tu
    obtain ⟨G₁,t₁,right⟩ := a₁.tailPreparation (L := L) (W := W) H hw ha ad num bank chart prod la ja tv
    obtain ⟨G₂,t₂,out⟩ := a₂.tailPreparation (L := L) (W := W) H hw ha ad num bank chart prod la la td
    exact ⟨G₀,G₁,G₂,t₀,t₁,t₂,fun _ _ _ l' r' o' => twoReadyTriangle H trees num bank chart prod ad
      la ja (left' _ _ l') (right _ _ r') (out _ _ o')⟩
  have sub' : le a l := .inl al
  have aj : le a j := (jl _).mp al
  refine ⟨U₀,U₁,D,tu,tv,td,?_⟩
  intro D₀ D₁ D₂ ls rs os
  exact ⟨D₀,D₁,D₂,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
    ls.complete H ha chart left.graphs hl sub' hj aj,rs.complete H ha chart right'.graphs hl sub' hj aj,
    os.complete H ha chart pair'.graphs hl sub' hl sub'⟩

#print axioms TwoMeetsBelow.complete
#print axioms twoPrepareTriangle
end IU4102.Native
