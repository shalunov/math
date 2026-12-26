import IU1083Products

/-! Replacement for the actual pair names in the choice construction.
The parameters are ordinary ground sets and there is no valuation here. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing ZFSet Represented
variable {M C X a J F : Z} {n : ℕ}

namespace PairNames

def Up (M C x y u : Z) : Prop :=
  ∀ z ∈ M, z ∈ u ↔ ∃ p ∈ C, z = pair x p ∨ z = pair y p
def Triple (M C x y z : Z) : Prop :=
  ∃ u ∈ M, ∃ v ∈ M, Up M C x x u ∧ Up M C x y v ∧ Up M C u v z
def Output (M C t z : Z) := ∃ x ∈ M, ∃ y ∈ M, t = pair x y ∧ Triple M C x y z

theorem up_def (C x y u : Fin n) :
    Represented (fun M e => Up M (e C) (e x) (e y) (e u)) := by
  unfold Up
  apply every
  apply equiv
  · apply member
  apply existsIn
  apply either <;> apply pairEq

theorem output_def : Represented (fun M (e : Env 3) => Output M (e 2) (e 1) (e 0)) := by
  unfold Output Triple
  apply Represented.some
  apply Represented.some
  apply both
  · apply pairEq
  apply Represented.some
  apply Represented.some
  apply both
  · apply up_def
  apply both <;> apply up_def

variable (b : Basic M) (g : GroundBase M) (hc : C ∈ M)
include g hc in
theorem up_mem {x y : Z} (hx : x ∈ M) (hy : y ∈ M) : up C x y ∈ M :=
  g.prod (g.upair hx hy) hc

include b g hc in
theorem up_iff {x y u : Z} (hx : x ∈ M) (hy : y ∈ M) (hu : u ∈ M) :
    Up M C x y u ↔ u = up C x y := by
  have r (z : Z) : z ∈ up C x y ↔ ∃ p ∈ C, z = pair x p ∨ z = pair y p := by
    rw [up,mem_prod]
    constructor
    · rintro ⟨w,hw,p,hp,rfl⟩
      rcases mem_pair.mp hw with rfl|rfl
      · exact ⟨_,hp,.inl rfl⟩
      · exact ⟨_,hp,.inr rfl⟩
    · rintro ⟨p,hp,e|e⟩
      · exact ⟨_,mem_pair.mpr (.inl rfl),_,hp,e⟩
      · exact ⟨_,mem_pair.mpr (.inr rfl),_,hp,e⟩
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ M
    · exact (h z hz).trans (r z).symm
    exact iff_of_false (fun t => hz (b.trans.mem_trans t hu))
      (fun t => hz (b.trans.mem_trans t (up_mem g hc hx hy)))
  · rintro rfl z _
    exact r z

include b g hc in
theorem output_iff {x y z : Z} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
    Output M C (pair x y) z ↔ z = pn C x y := by
  have hu := up_mem g hc hx hx
  have hv := up_mem g hc hx hy
  constructor
  · rintro ⟨_,_,_,_,e,u,hu',v,hv',p,q,r⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [(up_iff b g hc hu' hv' hz).mp r,(up_iff b g hc hx hx hu').mp p,
      (up_iff b g hc hx hy hv').mp q]
    rfl
  · rintro rfl
    exact ⟨_,hx,_,hy,rfl,_,hu,_,hv,(up_iff b g hc hx hx hu).mpr rfl,
      (up_iff b g hc hx hy hv).mpr rfl,(up_iff b g hc hu hv hz).mpr rfl⟩

def selected (X a J F : Z) := pairSep (fun x y => ∃ i ∈ a, pair x i ∈ J ∧
    pair i y ∈ F) X (children F)

theorem selection : ∀ᶠ M in finiteZFC, ∀ X ∈ M, ∀ a ∈ M, ∀ J ∈ M, ∀ F ∈ M,
    selected X a J F ∈ M := by
  have h : Represented (fun _ (e : Env 5) => ∃ i ∈ e 2, pair (e 0) i ∈ e 3 ∧
      pair i (e 1) ∈ e 4) := by
    apply existsIn
    apply both <;> apply pairMem
  filter_upwards [ground,h.pairs] with M G k X hx a ha J hj F hf
  exact k _ (((nilIn.push hf).push hj).push ha) _ hx _ (child_mem hf G)

theorem pairs_mem : ∀ᶠ M in finiteZFC, ∀ C ∈ M, ∀ X ∈ M, ∀ a ∈ M, ∀ J ∈ M, ∀ F ∈ M,
    codedPairs C X a J F ∈ M := by
  filter_upwards [basic,ground,selection,output_def.image] with M B G s k C hC X hX a ha J hj F hf
  have hS := s _ hX _ ha _ hj _ hf
  have hm (x y : Z) (hx : x ∈ X) (hy : y ∈ children F) :=
    up_mem G hC (up_mem G hC (B.trans.mem_trans hx hX) (B.trans.mem_trans hx hX))
      (up_mem G hC (B.trans.mem_trans hx hX) (B.trans.mem_trans hy (child_mem hf G)))
  have eq {x y z : Z} (hx : x ∈ X) (hy : y ∈ children F) (hz : z ∈ M) :=
    output_iff B G hC (B.trans.mem_trans hx hX) (B.trans.mem_trans hy (child_mem hf G)) hz
  obtain ⟨Y,hY,e⟩ := k _ (nilIn.push hC) _ hS (by
    intro t ht
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp ht
    have h := hm x y hx hy
    exact ⟨_,h,(eq hx hy h).mpr rfl,fun z hz => (eq hx hy hz).mp⟩)
  suffices Y = codedPairs C X a J F by rwa [← this]
  apply ZFSet.ext
  intro z
  rw [codedPairs,mem_range]
  constructor
  · intro hz
    have hzM := B.trans.mem_trans hz hY
    obtain ⟨t,ht,p⟩ := (e _ hzM).mp hz
    obtain ⟨x,hx,y,hy,rfl,i,hi,u,v⟩ := mem_pairSep.mp ht
    exact ⟨⟨(⟨x,hx⟩,⟨i,hi⟩,⟨y,hy⟩),u,v⟩,((eq hx hy hzM).mp p).symm⟩
  · rintro ⟨⟨⟨x,i,y⟩,u,v⟩,rfl⟩
    have h := hm _ _ x.property y.property
    exact (e _ h).mpr ⟨_,mem_pairSep.mpr ⟨_,x.property,_,y.property,rfl,_,i.property,u,v⟩,
      (eq x.property y.property h).mpr rfl⟩

end PairNames
end IU1083.FO
