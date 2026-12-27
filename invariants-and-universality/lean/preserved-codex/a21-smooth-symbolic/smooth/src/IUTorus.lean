import IUJets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Smooth area-preserving torus automorphisms represented by equivariant plane lifts. -/
noncomputable section
open Filter Function Topology Set MeasureTheory
open scoped ContDiff
namespace ToralAbC

abbrev C := AddCircle (1 : ℝ)
abbrev Torus := C × C
def area : Measure Torus := (volume : Measure C).prod volume
instance : IsProbabilityMeasure area where
  measure_univ := by
    rw [area, ← univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ]
    simp

def πT (x : V) : Torus := (x.1,x.2)
theorem quotientT : IsQuotientMap πT := by
  have ho : IsOpenMap (fun x : ℝ => (x : C)) := QuotientAddGroup.isOpenMap_coe
  have hc : Continuous (fun x : ℝ => (x : C)) := AddCircle.continuous_mk' _
  have hs : Surjective (fun x : ℝ => (x : C)) := QuotientAddGroup.mk'_surjective _
  exact (ho.prodMap ho).isQuotientMap (hc.prodMap hc) (hs.prodMap hs)

def down (f : V → V) (x : Torus) : Torus := πT (f (surjInv quotientT.surjective x))

def Deck (f : V → V) := ∀ x z, f (x + vec z) = f x + vec z
def Covers (f : V → V) := ∀ x, down f (πT x) = πT (f x)

theorem Deck.covers {f : V → V} (hf : Deck f) : Covers f := by
  intro x
  let y := surjInv quotientT.surjective (πT x)
  have he : πT y = πT x := surjInv_eq _ _
  have hi (a b : ℝ) (e : (a : C) = b) : ∃ z : ℤ, (z : ℝ) = a - b := by
    obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp e
    exact ⟨z,by simpa using hz⟩
  obtain ⟨m,hm⟩ := hi y.1 x.1 (congrArg Prod.fst he)
  obtain ⟨n,hn⟩ := hi y.2 x.2 (congrArg Prod.snd he)
  have hy : y = x + vec (m,n) := by
    ext <;> simp [vec,hm,hn]
  have hp (a : ℝ) (z : ℤ) : ((a + z : ℝ) : C) = a := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨z,by simp⟩
  change πT (f y) = πT (f x)
  rw [hy,hf]
  exact Prod.ext (hp _ m) (hp _ n)

theorem Deck.cont {f : V → V} (hf : Deck f) (hc : Continuous f) : Continuous (down f) := by
  rw [quotientT.continuous_iff, show down f ∘ πT = πT ∘ f from funext hf.covers]
  exact quotientT.continuous.comp hc

theorem Deck.comp {f g : V → V} (hf : Deck f) (hg : Deck g) : Deck (f ∘ g) := by
  intro x z
  rw [comp_apply, hg x z, hf (g x) z, comp_apply]

theorem Deck.down_comp {f g : V → V} (hf : Deck f) (hg : Deck g) :
    down (f ∘ g) = down f ∘ down g := by
  funext x
  obtain ⟨y,rfl⟩ := quotientT.surjective x
  rw [(hf.comp hg).covers,comp_apply,comp_apply,hg.covers,hf.covers]

theorem down_id : down id = id := by
  funext x
  exact surjInv_eq _ x

/-- Both lifts are actual smooth inverse maps. The two laws refer to a single fixed
probability measure, not to varying abstract measure spaces. -/
structure Lift where
  up : V → V
  rev : V → V
  left : LeftInverse rev up
  right : LeftInverse up rev
  smooth : ContDiff ℝ ∞ up
  rsmooth : ContDiff ℝ ∞ rev
  deck : Deck up
  rdeck : Deck rev
  law : MeasurePreserving (down up) area area
  rlaw : MeasurePreserving (down rev) area area

namespace Lift

def symm (f : Lift) : Lift :=
  ⟨f.rev,f.up,f.right,f.left,f.rsmooth,f.smooth,f.rdeck,f.deck,f.rlaw,f.law⟩

def torus (f : Lift) : Torus ≃ₜ Torus where
  toFun := down f.up
  invFun := down f.rev
  left_inv := by
    intro x
    obtain ⟨y,rfl⟩ := quotientT.surjective x
    rw [f.deck.covers,f.rdeck.covers,f.left]
  right_inv := by
    intro x
    obtain ⟨y,rfl⟩ := quotientT.surjective x
    rw [f.rdeck.covers,f.deck.covers,f.right]
  continuous_toFun := f.deck.cont f.smooth.continuous
  continuous_invFun := f.rdeck.cont f.rsmooth.continuous

def one : Lift where
  up := id
  rev := id
  left := fun _ => rfl
  right := fun _ => rfl
  smooth := contDiff_id
  rsmooth := contDiff_id
  deck := fun _ _ => rfl
  rdeck := fun _ _ => rfl
  law := by rw [down_id]; exact MeasurePreserving.id _
  rlaw := by rw [down_id]; exact MeasurePreserving.id _

def comp (f g : Lift) : Lift where
  up := f.up ∘ g.up
  rev := g.rev ∘ f.rev
  left := fun x => by change g.rev (f.rev (f.up (g.up x))) = x; rw [f.left,g.left]
  right := fun x => by change f.up (g.up (g.rev (f.rev x))) = x; rw [g.right,f.right]
  smooth := f.smooth.comp g.smooth
  rsmooth := g.rsmooth.comp f.rsmooth
  deck := f.deck.comp g.deck
  rdeck := g.rdeck.comp f.rdeck
  law := by rw [f.deck.down_comp g.deck]; exact f.law.comp g.law
  rlaw := by rw [g.rdeck.down_comp f.rdeck]; exact g.rlaw.comp f.rlaw

end Lift

def shift (t : ℝ) (x : V) : V := x + (t,0)

theorem deck_shift (t : ℝ) : Deck (shift t) := fun _ _ => add_right_comm _ _ _

theorem rotate_law (t : ℝ) : MeasurePreserving (down (shift t)) area area := by
  have he : down (shift t) = Prod.map (fun a : C => a + (t : C)) (id : C → C) := by
    funext x
    obtain ⟨y,rfl⟩ := quotientT.surjective x
    rw [(deck_shift t).covers]
    simp [shift,πT]
  rw [he]
  exact (measurePreserving_add_right volume (t : C)).prod (MeasurePreserving.id _)

def rotation (t : ℝ) : Lift where
  up := shift t
  rev := shift (-t)
  left := fun x => by ext <;> simp [shift]
  right := fun x => by ext <;> simp [shift]
  smooth := contDiff_id.add contDiff_const
  rsmooth := contDiff_id.add contDiff_const
  deck := deck_shift t
  rdeck := deck_shift (-t)
  law := rotate_law t
  rlaw := rotate_law (-t)

def conjugate (H : Lift) (t : ℝ) := H.comp ((rotation t).comp H.symm)

def Both (k : ℕ) (r : ℝ) (f g : Lift) :=
  Bound k r f.up g.up ∧ Bound k r f.rev g.rev

private theorem law_limit {u : ℕ → V → V} {v : V → V}
    (hc : Continuous v) (hv : TendstoUniformly u v atTop) (hd : Deck v)
    (hl : ∀ n, MeasurePreserving (down (u n)) area area) :
    MeasurePreserving (down v) area area := by
  have hm := (hd.cont hc).measurable
  refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  have H : Tendsto (fun n => ∫ x, f (down (u n) x) ∂area) atTop
      (𝓝 (∫ x, f (down v x) ∂area)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hl n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _) ?_
    exact ae_of_all _ fun x => (f.continuous.comp quotientT.continuous).continuousAt.tendsto.comp
      (hv.tendsto_at (surjInv quotientT.surjective x))
  apply tendsto_nhds_unique H
  have he (n : ℕ) : (∫ x, f (down (u n) x) ∂area) = ∫ x, f x ∂area := by
    rw [← integral_map (hl n).measurable.aemeasurable f.continuous.aestronglyMeasurable,
      (hl n).map_eq]
  simp_rw [he]
  exact tendsto_const_nhds

private theorem deck_limit {u : ℕ → V → V} {v : V → V}
    (hv : TendstoUniformly u v atTop) (hd : ∀ n, Deck (u n)) : Deck v := by
  intro x z
  have h := hv.tendsto_at (x + vec z)
  simp_rw [fun n => hd n x z] at h
  exact tendsto_nhds_unique h ((hv.tendsto_at x).add tendsto_const_nhds)

private theorem inverse_limit {u w : ℕ → V → V} {v y : V → V}
    (hv : TendstoUniformly u v atTop) (hy : TendstoUniformly w y atTop)
    (hc : Continuous y) (hi : ∀ n, LeftInverse (w n) (u n)) : LeftInverse y v := by
  intro x
  have h := hy.tendsto_comp hc.continuousAt (hv.tendsto_at x)
  simp_rw [fun n => hi n x] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem lift_limit (u : ℕ → Lift) {d : ℕ → ℝ} (hd : Summable d)
    {K : ℕ → ℕ} (hm : Monotone K) (hK : ∀ i, i ≤ K i)
    (hb : ∀ n, Both (K n) (d n) (u n) (u (n+1))) :
    ∃ v : Lift, (∀ n, Both (K n) (tail d n) (u n) v) ∧
      TendstoUniformly (fun n => (u n).up) v.up atTop ∧
      TendstoUniformly (fun n => (u n).rev) v.rev atTop := by
  obtain ⟨f,hf,hsf,htf⟩ := smooth_limit (fun n => (u n).up) (fun n => (u n).smooth)
    hd hm hK (fun n => (hb n).1)
  obtain ⟨g,hg,hsg,htg⟩ := smooth_limit (fun n => (u n).rev) (fun n => (u n).rsmooth)
    hd hm hK (fun n => (hb n).2)
  have df := deck_limit hf (fun n => (u n).deck)
  have dg := deck_limit hg (fun n => (u n).rdeck)
  exact ⟨⟨f,g,inverse_limit hf hg hsg.continuous (fun n => (u n).left),
      inverse_limit hg hf hsf.continuous (fun n => (u n).right),hsf,hsg,df,dg,
      law_limit hsf.continuous hf df (fun n => (u n).law),
      law_limit hsg.continuous hg dg (fun n => (u n).rlaw)⟩,
    fun n => ⟨htf n,htg n⟩,hf,hg⟩

end ToralAbC
