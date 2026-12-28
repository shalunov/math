import IUA41Mask
import IUA41Projection

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (boolXor)
attribute [local instance] boolXor
namespace IUA41


def OnCone (P : Cantor → Prop) : Prop :=
  ∃ b : Cantor, ∀ x, ActualTuringLe b x → P x

theorem OnCone.inter {P Q : Cantor → Prop} (hp : OnCone P) (hq : OnCone Q) :
    OnCone fun x => P x ∧ Q x := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,hq⟩ := hq
  exact ⟨pair p q, fun x h =>
    ⟨hp x ((pairL _ _).trans h), hq x ((pairR _ _).trans h)⟩⟩

theorem OnCone.weaken {P Q : Cantor → Prop} (hp : OnCone P) (h : ∀ x, P x → Q x) :
    OnCone Q := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨p, fun x hx => h x (hp x hx)⟩

namespace TapeAction
open Shear

def pack (v : Cantor × Triple) := Y v.1 v.2
def unpack (x : Cantor) : Cantor × Triple :=
  (even (even x), odd x, even (odd (even x)), odd (odd (even x)))

theorem unpack_pack (v : Cantor × Triple) : unpack (pack v) = v := by
  simp only [unpack,pack,Y,held,even_pair,odd_pair]

theorem pack_cont : Continuous pack :=
  cont_pair (cont_pair continuous_fst (cont_pair continuous_snd.snd.fst
    continuous_snd.snd.snd)) continuous_snd.fst

theorem unpack_cont : Continuous unpack :=
  (cont_even.comp cont_even).prodMk (cont_odd.prodMk
    ((cont_even.comp (cont_odd.comp cont_even)).prodMk (cont_odd.comp (cont_odd.comp cont_even))))

theorem continuous_Y (a : Cantor) : Continuous (Y a) :=
  pack_cont.comp (continuous_const.prodMk continuous_id)

theorem injective_Y (a : Cantor) : Function.Injective (Y a) := by
  intro x y h
  have e : unpack (pack (a,x)) = unpack (pack (a,y)) := congrArg unpack h
  rw [unpack_pack, unpack_pack] at e
  exact congrArg Prod.snd e

theorem base_le (a : Cantor) (x : Triple) : ActualTuringLe a (Y a x) :=
  (pairL _ _).trans (pairL _ _)

def preservesY (a : Cantor) (f : Triple → Triple) :=
  ∀ x, actualDegree (Y a (f x)) = actualDegree (Y a x)

/-- A single fixed real codes a finite family of continuously
parameterized involutions. It is chosen before the base a. -/
theorem same_family {ι : Type} [Finite ι] [AddCommGroup ι] (F : Cantor → Family ι Triple)
    (hf : ∀ i, Continuous (fun v : Cantor × Triple => (F v.1).move i v.2)) :
    OnCone fun a => ∀ i, preservesY a ((F a).move i) := by
  let g (i : ι) (v : Cantor × Triple) := pack (v.1,(F v.1).move i v.2)
  have hg (i : ι) : Continuous (g i ∘ unpack) :=
    (pack_cont.comp (continuous_fst.prodMk (hf i))).comp unpack_cont
  choose c hc using fun i => continuous_code (hg i)
  obtain ⟨b,hb⟩ := upper_finite c
  refine ⟨b, fun a ha i x => ?_⟩
  have le (u : Triple) : ActualTuringLe (Y a ((F a).move i u)) (Y a u) := by
    have hr := hc i (pack (a,u))
    rw [Function.comp_apply,unpack_pack] at hr
    exact hr.trans (pairLE ((hb i).trans (ha.trans (base_le a u))) (ActualTuringLe.refl _))
  refine (actualDegree_eq_iff _ _).mpr ⟨le x,?_⟩
  simpa only [(F a).inv] using le ((F a).move i x)

set_option maxRecDepth 4096 in
theorem lin_cont (e : Addresses) (i : Params Index)
    {A : Type} [TopologicalSpace A] {a x : A → Cantor}
    (ha : Continuous a) (hx : Continuous x) :
    Continuous fun v => lin (inputs e) (param e (a v)) i (x v) :=
  ((Coeff.cont _ i.1).comp hx).add ((Oct.continuous_scale _).comp ((param_cont e).comp ha))

set_option maxRecDepth 4096 in
theorem all_preserve (e : Addresses) :
    OnCone fun a => Six (inputs e) (param e a) (preservesY a) := by
  have ha := same_family (fun a => A (inputs e) (param e a)) (fun i =>
    (continuous_snd.fst.add (lin_cont e i continuous_fst continuous_snd.snd.fst)).prodMk
      continuous_snd.snd)
  have hb := same_family (fun _ => B) (fun i =>
    continuous_snd.fst.prodMk ((continuous_snd.snd.fst.add
      ((Oct.continuous_scale i).comp continuous_snd.snd.snd)).prodMk continuous_snd.snd.snd))
  have hc := same_family (fun _ => C) (fun i =>
    continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
      (continuous_snd.snd.snd.add ((Oct.continuous_scale i).comp continuous_snd.fst))))
  have hab := same_family (fun _ => AB (inputs e)) (fun i =>
    (continuous_snd.fst.add ((Coeff.cont (inputs e) i.1).comp continuous_snd.snd.snd)).prodMk
      continuous_snd.snd)
  have hbc := same_family (fun _ => BC) (fun i =>
    continuous_snd.fst.prodMk ((continuous_snd.snd.fst.add
      ((Oct.continuous_scale i).comp continuous_snd.fst)).prodMk continuous_snd.snd.snd))
  have hac := same_family (fun a => AC (inputs e) (param e a)) (fun i =>
    continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk (continuous_snd.snd.snd.add
      (lin_cont e i continuous_fst continuous_snd.snd.fst))))
  apply (ha.inter (hb.inter (hc.inter (hab.inter (hbc.inter hac))))).weaken
  rintro _ ⟨a,b,c,ab,bc,ac⟩
  exact ⟨a,b,c,ab,bc,ac⟩

end TapeAction
end IUA41
