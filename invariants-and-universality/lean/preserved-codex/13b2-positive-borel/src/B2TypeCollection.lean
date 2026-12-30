import B2TypeFirst
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {L₀ : (Nat → V.obj) → V.obj → V.obj → Prop}

/-- An internal uniform strict bound on first occurrences, including
    diagrams with nonstandard formula numbers and sequence parameters. -/
theorem definableTypes.bound (h : definableTypes V L₀)
    (a : ∀ T i, L₀ s T i → V.Ordinal i) (U : V.obj) :
    ∃ b, V.Ordinal b ∧ ∀ T, V.mem T U → (∃ i, L₀ s T i) →
      ∃ j, V.mem j b ∧ firstTypeLevel V L₀ s T j := by
  obtain ⟨D,d⟩ := V.cut U s (fun u => ∃ i, L₀ (fun k => u (k+1)) (u 0) i)
    (D.some (h 2 1 0))
  change ∀ T, V.mem T D ↔ V.mem T U ∧ ∃ i, L₀ s T i at d
  obtain ⟨φ,x⟩ := h.first 2 1 0
  have val T i : φ.holds V.mem (push i (push T s)) ↔ firstTypeLevel V L₀ s T i := x _
  obtain ⟨B,b⟩ := V.laws.replacement φ s D (by
    intro T t
    obtain ⟨_,i,l⟩ := (d T).mp t
    obtain ⟨j,p⟩ := h.choose a l
    exact ⟨j,(val T j).mpr p,fun k o => firstTypeLevel.eq a ((val T k).mp o) p⟩)
  have ord : ∀ i, V.mem i B → V.Ordinal i := by
    intro i ib
    obtain ⟨T,_,l⟩ := (b i).mp ib
    exact a _ _ ((val T i).mp l).1
  have u := union_ordinals_native ord
  refine ⟨_,ordinal_succ_native u,?_⟩
  rintro T t ⟨i,l⟩
  obtain ⟨j,p⟩ := h.choose a l
  have jb := (b j).mpr ⟨T,(d T).mpr ⟨t,i,l⟩,(val T j).mpr p⟩
  refine ⟨j,?_,p⟩
  rcases ord_compare (ord _ jb) u with r|r
  · exact (V.mem_succ _ _).mpr (.inr (V.laws.ext _ _ (fun z =>
      ⟨fun q => (V.laws.union_spec _ _).mpr ⟨j,jb,q⟩,r z⟩)))
  exact (V.mem_succ _ _).mpr (.inl r)


end IU13B2.Dyadic.InternalTree.Loom
