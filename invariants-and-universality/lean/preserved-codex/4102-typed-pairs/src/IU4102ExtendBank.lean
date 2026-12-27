import IU4102ExtendRow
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

theorem relPastBank (pr : past U i S) :
    rel S r m n ↔ r ∈ i ∧ rel U r m n := by
  constructor
  · rintro ⟨f,rf,mn⟩
    have p := (valPast pr).mp rf
    exact ⟨p.1,f,p.2,mn⟩
  · rintro ⟨ri,f,rf,mn⟩
    exact ⟨f,(valPast pr).mpr ⟨ri,rf⟩,mn⟩

theorem CoherentPrefix.extend (H : ZF V) (trees : AddressTrees w a L W)
    (ou : ord u) (ua : sub u a) (pre : CoherentPrefix w a L W u U D D') :
    ∃ T, TreeAction w a L W T ∧ BankBelow U T u ∧
      ∀ i k l d, i ∉ u → rel T i k l → FreeSlot a L W i k d → FreeSlot a L W i l d := by
  obtain ⟨Z,rZ⟩ := graphSpace H w w
  obtain ⟨Y,rY⟩ := sep H Z (SlotPermutation w)
    (permutationF 1 0) (fun _ => w) (by intro; simp only [permutationS,push])
  have spec (f : V) : f ∈ Y ↔ SlotPermutation w f :=
    (rY f).trans (and_iff_right_of_imp fun g => (rZ f).mpr g.1)
  have bank {T i : V} (g : maps T i Y) : SlotBank w i T :=
    ⟨retype g fun _ f v' => (spec f).mp (typed g v').2⟩
  obtain ⟨T,gt,steps⟩ := play (b := Y) H trees.height (ExtendRow w a L W u U)
    (extendRowF 3 4 5 6 7 8 2 1 0) (push w (push a (push L (push W (push u (fun _ => U))))))
    (by intros; simp only [extendRowS,push])
    (by
      intro i _ S gS
      obtain ⟨f,pf,read⟩ := trees.nextPermutation H pre.toSlotBank (bank gS)
      exact ⟨f,(spec f).mpr pf,fun g gy => read g ((spec g).mp gy)⟩)
  have keep : BankBelow U T u := by
    intro i iu k l
    obtain ⟨f,tf⟩ := total gt (ua i iu)
    obtain ⟨S,pr⟩ := pastExists H T i
    have uf := ((steps i (ua i iu) S pr f tf).resolve_right fun s => s.1 iu).2
    constructor
    · rintro ⟨g,ug,kl⟩
      exact ⟨f,tf,(unique pre.family ug uf) ▸ kl⟩
    · rintro ⟨g,tg,kl⟩
      exact ⟨f,uf,(unique gt tg tf) ▸ kl⟩
  have next {i k l S : V} (out : i ∉ u) (kl : rel T i k l) (pr : past T i S) :
      NextSlot w a L W i S k l := by
    obtain ⟨f,tf,kl⟩ := kl
    have rule := ((steps i (typed gt tf).1 S pr f tf).resolve_left fun h' => out h'.1).2
    exact ((rule k l).mp kl).2
  refine ⟨T,⟨bank gt,?_⟩,keep,?_⟩
  · intro i r k l m n kl mn
    by_cases ri : r ∈ i
    · by_cases iu : i ∈ u
      · exact pre.parent i r k l m n ((keep i iu k l).mpr kl)
          ((keep r (ou.1 i iu r ri) m n).mpr mn)
      obtain ⟨S,pr⟩ := pastExists H T i
      have ga := pastMaps gt (trees.height.1 i ((bank gt).types kl).1) pr
      exact trees.parentMoveLaw H (bank ga) (next iu kl pr).2.1
        ((relPastBank pr).mpr ⟨ri,mn⟩)
    exact iff_of_false (fun km => ri (trees.parentType km).1)
      (fun ln => ri (trees.parentType ln).1)
  · intro i k l d out kl kd
    obtain ⟨S,pr⟩ := pastExists H T i
    obtain ⟨e,ke,le'⟩ := (next out kl pr).2.2
    exact (trees.digitEq ke kd) ▸ le'


end IU4102.Native
