import Separator922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

open TypicalConstantSelection (Projection fieldRead FieldInvariant LightfaceDelta11)

theorem simple_an {p : X → Prop} (h : Simple p) : an (fun x _ => p x) := by
  obtain ⟨P,hp,e⟩ := h
  have f := IU923.proj_of_ar (p := fun r => P r 0) (hp.sub (const 0)) (tape_fn 0)
  obtain ⟨t,g,v⟩ := IU923.Basis.to_projection (S := {x | p x}) (f.congr (fun x => by
    exact (exists_congr (fun _ => and_comm)).trans (e x 0).symm))
  exact ⟨_,pre g (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)),fun x _ => v x⟩

theorem an_simple {p : X → Prop} (h : an (fun x _ => p x)) : Simple p := by
  obtain ⟨t,g,v⟩ := h
  have a : Ar (fun r (_ : ℕ) => ∀ n, t (pref (data r) n,pref (data r) n,pref (IU923.tape 1 r) n)) :=
    Ar.all ((((pref_fn 0).pair ((pref_fn 0).pair (pref_fn 1))).subst (.atom g)).sub snd)
  refine ⟨_,a,fun x _ => (v x x).trans ?_⟩
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨r,hr⟩ := tape_surj (fun j => if j = 0 then x else z)
    exact ⟨r,hr 0,by rw [show data r = x from hr 0,hr 1]; exact hz⟩
  rintro ⟨r,rfl,d⟩
  exact ⟨_,d⟩

def first (x : X) := array (left ∘ x)
def last (x : X) := right ∘ x

theorem first_prod (w y) : first (prod w y) = w := by
  unfold first
  rw [show left ∘ prod w y = flat w by funext i; simp [prod,left]]
  exact array_flat w

theorem last_prod (w y) : last (prod w y) = y := by funext i; simp [last,right,prod]

def orbit (x y : X) := F (first x) (first y) ∧ last x = last y

theorem ar_first : Arithmetic (fun x y => F (first x) (first y)) := by
  · unfold F
    apply Ar.ex
    apply Ar.all
    apply (Ar.le (snd.comp fst) snd).imp
    apply Ar.ex
    apply Ar.all
    apply (Ar.le (snd.comp fst) snd).imp
    have f : Computable (fun z : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => pair z.1.1.2 z.2) :=
      Primrec₂.natPair.to_comp.comp (snd.comp (fst.comp fst)) snd
    have b : Computable (fun n => left n == 1) :=
      (Primrec.beq.comp pl (Primrec.const 1)).to_comp
    exact (((tape_fn 0).sub f).map b).eq (((dataFn 0).sub f).map b)

theorem ar_orbit : Arithmetic orbit := by
  apply Ar.conj ar_first
  simp only [funext_iff]
  exact Ar.all ((((tape_fn 0).map pr.to_comp).eq ((dataFn 0).map pr.to_comp)).sub snd)

theorem both_light {p : X → Prop} (h : Both p) :
    LightfaceDelta11 {z | p (prod z.1 z.2)} := by
  obtain ⟨n,v,e⟩ := unary (P := p) ⟨simple_an h.1,simple_an h.2⟩
  have g : field n = {z | p (prod z.1 z.2)} := Set.ext fun z => e _
  rw [← g]
  exact field_light_of_valid v

theorem field_simple {P : Set (W × X)} (h : Projection fieldRead P) :
    Simple (fun x => (first x,last x) ∈ P) :=
  an_simple (read_pair (field_read h))

theorem input_simple {B : Set W} (h : analytic B) :
    Simple (fun x => first x ∈ B) := by
  obtain ⟨_,hc,e⟩ := h
  have f : Primrec (fun a : T => a.1.map bit) :=
    Primrec.list_map Primrec.fst (Primrec₂.mk (pr_bit.comp Primrec.snd))
  apply an_simple
  refine ⟨_,pre hc (f.pair (Primrec.snd.comp Primrec.snd)),fun x _ => ?_⟩
  have d : flat (first x) = bit ∘ x := by
    funext i
    simp [first,flat,array,bit,Bool.toNat]
  simp only [e,d,pref,List.map_map]

theorem invariant_lift {U V : Set (W × X)} (a : Simple (fun x => (first x,last x) ∈ U))
    (b : Simple (fun x => (first x,last x) ∈ V)) (e : Disjoint U V)
    (h : FieldInvariant TypicalConstantSelection.F V) :
    ∃ Z : Set (W × X), LightfaceDelta11 Z ∧ FieldInvariant TypicalConstantSelection.F Z ∧
      U ⊆ Z ∧ Disjoint V Z := by
  obtain ⟨c,l,m,n,d⟩ := invariant_separator ar_orbit a b
    (fun _ k => Set.disjoint_left.mp e k) (fun x y r v => by
      change last y ∈ Prod.mk (first y) ⁻¹' V
      rw [← r.2,← h _ _ ((F_window _ _).mp r.1)]
      exact v)
  refine ⟨_,both_light l,?_,?_,?_⟩
  · intro w u g
    have r := (F_window _ _).mpr g
    ext y
    exact ⟨d _ _ (by simp only [orbit,first_prod,last_prod,and_true]; exact r.symm),
      d _ _ (by simp only [orbit,first_prod,last_prod,and_true]; exact r)⟩
  · rintro ⟨w,y⟩ f
    exact m (prod w y) (by rw [first_prod,last_prod]; exact f)
  apply Set.disjoint_left.mpr
  rintro ⟨w,y⟩ g
  exact n (prod w y) (by rw [first_prod,last_prod]; exact g)

end
end RealTests
end IU922
