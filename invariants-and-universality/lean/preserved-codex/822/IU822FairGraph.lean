import IU822FairCuts

/-! The internal graph of the fair-coin cuts. On a disjoint sequence the
partial sums are the values of the increasing initial unions. Countable
additivity then follows from the strict-cut continuity criterion. -/
namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Code DiagProb Budget MeasureLimits
noncomputable section
universe u
variable {M : Type u} [L.Structure M]

theorem coin_graph (h : M ⊨ zf) :
    ∃ μ D C : M, borelFamily D ∧ graph μ D C ∧
      ∀ X v, borel X → (app μ X v ↔ coinValue X v) := by
  obtain ⟨D,hD,_⟩ := zf_borelFamily h
  obtain ⟨W,hW⟩ := zf_omega h
  obtain ⟨P,hP⟩ := zf_productBound h W W
  obtain ⟨C,hC⟩ := zf_power h P
  have hd : (Set.univ : Set M).Definable₂ L {p | coinEntry p.1 p.2} :=
    parameters (M := M) (n := 0) (k := 2)
      (dcoinEntry (α := Fin 0 ⊕ Fin 2) (.inr 0) (.inr 1)) Fin.elim0
  have hc : ∀ X v, mem X D → coinValue X v → mem v C := by
    intro X v _ hv
    apply (hC v).mpr
    intro p hp
    obtain ⟨a,b,hab,hf,_⟩ := (hv p).mp hp
    exact hP p a b ((hW.mem_iff _).mpr hf.1) ((hW.mem_iff _).mpr hf.2.1) hab
  obtain ⟨μ,hg,he⟩ := CodeChoice.replaceGraph h D C coinValue hd (fun X _ => coin_exists h X) hc
  exact ⟨μ,D,C,hD,hg,fun X v hx => he X v ((hD.2 X).mpr hx)⟩

namespace Series

def prefixMass (μ F i v : M) : Prop := ∃ X, initPart F i X ∧ app μ X v

def prefixEntry (μ F i p : M) : Prop := ∃ v, orderedPair p i v ∧ prefixMass μ F i v

theorem dprefixMass {α : Type} (μ F i v : α) :
    Expressible (M := M) (fun valuation => prefixMass (valuation μ) (valuation F) (valuation i) (valuation v)) :=
  dex (dand (dinitPart (.inl F) (.inl i) (.inr ())) (dapp (.inl μ) (.inr ()) (.inl v)))

theorem dprefixEntry {α : Type} (μ F i p : α) :
    Expressible (M := M) (fun valuation => prefixEntry (valuation μ) (valuation F) (valuation i) (valuation p)) :=
  dex (dand (dorderedPair (.inl p) (.inl i) (.inr ())) (dprefixMass (.inl μ) (.inl F) (.inl i) (.inr ())))

theorem prefix_graph (h : M ⊨ zf) {μ D C F : M} (hD : borelFamily D)
    (hg : graph μ D C) (hf : sequenceIn F D)
    (hb : ∀ i A, nat i → app F i A → borel A) :
    ∃ S, sequenceIn S C ∧ ∀ i v, nat i → (app S i v ↔ prefixMass μ F i v) := by
  obtain ⟨W,hW⟩ := zf_omega h
  have hd : (Set.univ : Set M).Definable₂ L {p | prefixEntry μ F p.1 p.2} :=
    parameters (M := M) (n := 2) (k := 2)
      (dprefixEntry (α := Fin 2 ⊕ Fin 2) (.inl 0) (.inl 1) (.inr 0) (.inr 1)) ![μ,F]
  have ht : ∀ i, mem i W → ∃! v, prefixMass μ F i v := by
    intro i hi
    obtain ⟨X,hx,hbX⟩ := init_borel h hf hb i ((hW.mem_iff _).mp hi)
    obtain ⟨v,hv,_⟩ := hg.2 X ((hD.2 _).mpr hbX)
    refine ⟨v,⟨X,hx,hv⟩,?_⟩
    rintro w ⟨Y,hy,hw⟩
    have ey := portion.unique h hy hx
    subst Y
    exact app_unique hg hw hv
  obtain ⟨S,hS,eS⟩ := CodeChoice.replaceGraph h W C (prefixMass μ F) hd ht (by
    rintro _ _ _ ⟨_,_,hv⟩
    exact (app_typed hg hv).2)
  exact ⟨S,⟨W,hW,hS⟩,fun i v hi => eS i v ((hW.mem_iff _).mpr hi)⟩

theorem disjoint_prefix (h : M ⊨ zf) {F i X Y : M}
    (hd : disjointSequence F) (hi : nat i) (hx : initPart F i X)
    (hy : app F i Y) : ∀ r, mem r X → ¬mem r Y := by
  intro r hr
  obtain ⟨j,B,hj,hB,hrB⟩ := (hx r).mp hr
  have hne : j ≠ i := fun he => zf_no_mem_self h i (he ▸ hj)
  exact hd j i (hi.mem_nat h j hj) hi hne B Y hB hy r hrB

theorem prefix_sub (h : M ⊨ zf) {F i X U : M}
    (hi : nat i) (hx : initPart F i X) (hu : unionOf F U) : sub X U := by
  intro r hr
  obtain ⟨j,B,hj,hB,hrB⟩ := (hx r).mp hr
  exact (hu r).mpr ⟨j,B,hi.mem_nat h j hj,hB,hrB⟩

end Series

theorem graph_series (h : M ⊨ zf) {μ D C : M} (hD : borelFamily D)
    (hg : graph μ D C) (he : ∀ X v, borel X → (app μ X v ↔ coinValue X v))
    (hsplit : ∀ X Y U, borel X → borel Y → union2 X Y U →
      (∀ r, mem r X → ¬mem r Y) → ∀ t : Q h, below U t ↔ ∃ a b : Q h,
        (a = 0 ∨ below X a) ∧ (b = 0 ∨ below Y b) ∧ t < a + b)
    (hlim : ∀ F U, sequenceIn F D → unionOf F U → ∀ t : Q h,
      below U t → ∃ i X, nat i ∧ initPart F i X ∧ below X t)
    (hempty : ∀ o : M, zero o → app μ o o) : countablyAdditive μ D := by
  intro F hf hdis
  have hb : ∀ i A, nat i → app F i A → borel A := by
    obtain ⟨_,_,gF⟩ := hf
    exact fun _ A _ ha => (hD.2 A).mp (app_typed gF ha).2
  have val : ∀ X v, app μ X v → coinValue X v := by
    intro X v hv
    exact (he X v ((hD.2 X).mp (app_typed hg hv).1)).mp hv
  obtain ⟨U,hbU,hu⟩ := zf_borel_union h hf hb
  obtain ⟨v,hv,_⟩ := hg.2 U ((hD.2 U).mpr hbU)
  obtain ⟨S,hS,eS⟩ := Series.prefix_graph h hD hg hf hb
  have hpart : partialSums μ F S := by
    refine ⟨⟨C,hS⟩,?_,?_,?_⟩
    · intro i p hi hp
      obtain ⟨X,_,hμ⟩ := (eS i p hi).mp hp
      exact (val X p hμ).unit h ((hD.2 X).mp (app_typed hg hμ).1).1
    · obtain ⟨o,ho⟩ := zf_empty h
      exact ⟨o,ho,(eS o o (zero.nat h ho)).mpr ⟨o,init_empty F ho,hempty o ho⟩⟩
    · intro i j hi hij
      obtain ⟨X,hX,hbX⟩ := init_borel h hf hb i hi
      obtain ⟨Y,hY⟩ := read hf hi
      have hbY := hb i Y hi hY
      obtain ⟨Z,hbZ,hZ⟩ := union_borel_exists h hbX hbY
      obtain ⟨p,hp,_⟩ := hg.2 X ((hD.2 X).mpr hbX)
      obtain ⟨q,hq,_⟩ := hg.2 Z ((hD.2 Z).mpr hbZ)
      obtain ⟨w,hw,_⟩ := hg.2 Y ((hD.2 Y).mpr hbY)
      have hSX := (eS i p hi).mpr ⟨X,hX,hp⟩
      have hSZ := (eS j q (hi.succ h hij)).mpr ⟨Z,portion.step hf hij hX hY hZ,hq⟩
      exact ⟨Y,w,p,q,hY,hw,hSX,hSZ,
        coinValue.sum h (val X p hp) (val Y w hw) (val Z q hq) hbX.1 hbY.1 hbZ.1
          (hsplit X Y Z hbX hbY hZ (Series.disjoint_prefix h hdis hi hX hY))⟩
  refine ⟨U,v,S,hu,hv,hpart,?_⟩
  intro x y hxy
  let t := ratOf h hxy
  refine ((val U v hv).read t).trans ⟨?_,?_⟩
  · intro ht
    obtain ⟨i,X,hi,hX,hxt⟩ := hlim F U hf hu t ht
    obtain ⟨Y,hY,hbY⟩ := init_borel h hf hb i hi
    have ey := portion.unique h hY hX
    subst Y
    obtain ⟨p,hp,_⟩ := hg.2 X ((hD.2 _).mpr hbY)
    exact ⟨i,p,hi,(eS i p hi).mpr ⟨X,hX,hp⟩,((val X p hp).read t).mpr hxt⟩
  · rintro ⟨i,p,hi,hp,hpt⟩
    obtain ⟨X,hX,hμ⟩ := (eS i p hi).mp hp
    exact (((val X p hμ).read t).mp hpt).mono (Series.prefix_sub h hi hX hu)

end
end IU822Internal.Fair
