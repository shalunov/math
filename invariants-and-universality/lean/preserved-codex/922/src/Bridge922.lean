import Common922
import IU923Arith
import IU923Word
import IU923Trees

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open JPCube.Effective (Ar Fn RealVar Sigma11 graphTest)
open TypicalConstantSelection (Projection fieldRead digitRead decodeD decodeD_encode pr_decodeD)
open Encodable (encode)

theorem pref_word (z : X) (n : ℕ) : pref z n = List.ofFn fun i : Fin n => z i := by
  refine List.ext_getElem (by simp [pref]) (fun i hi hj => ?_)
  simp [pref]

theorem pref_fn (k : ℕ) : Fn (fun r n => pref (IU923.tape k r) n) := by
  simp only [pref_word]
  exact IU923.word_fn (IU923.tape_fn k)

theorem prefix_proj {A : Type} {c : A → X} {P : A → Prop} {t : S × S → Prop}
    (ht : ComputablePred t) (e : ∀ a, P a ↔ ∃ z : X, ∀ n, t (pref (c a) n,pref z n)) :
    IU923.proj c P := by
  let V (r : RealVar) := ∀ n, t (pref (IU923.tape 0 r) n,pref (IU923.tape 1 r) n)
  have hv : Ar (fun r (_ : ℕ) => V r) := by
    unfold V
    apply Ar.all
    exact (((pref_fn 0).pair (pref_fn 1)).subst (.atom ht)).sub Computable.snd
  refine ((IU923.proj_of_ar hv (IU923.tape_fn 0)).comp c).congr (fun a => ?_)
  rw [e]
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨IU923.tape 1 r,fun n => by rw [← he]; exact hr n⟩
  rintro ⟨z,hz⟩
  obtain ⟨r,hr⟩ := IU923.tape_surj (fun i => if i = 0 then c a else z)
  refine ⟨r,fun n => ?_,hr 0⟩
  rw [hr 0,hr 1]
  exact hz n

theorem field_proj {P : Set (W × X)} (h : Projection fieldRead P) :
    IU923.proj IU923.cp (fun p => p ∈ P) := by
  obtain ⟨t,ht,e⟩ := h
  have b : Primrec (fun a : S × S => bits a.1) := bits_pr.comp Primrec.fst
  have s : Primrec (fun a : S × S => a.1.map right) :=
    Primrec.list_map Primrec.fst (Primrec₂.mk (pr.comp Primrec.snd))
  refine prefix_proj (pre ht ((b.pair s).pair Primrec.snd)) (fun p => ?_)
  have l : (fun i => left i == 1) ∘ IU923.cp p = TypicalConstantSelection.flat p.1 := by
    funext i
    simp [left,IU923.cp,TypicalConstantSelection.flat]
  have r : right ∘ IU923.cp p = p.2 := by funext i; simp [right,IU923.cp]
  simp only [bits,pref,List.map_map,l,r]
  exact e p

theorem field_light {P : Set (W × X)} (h : TypicalConstantSelection.LightfaceDelta11 P) :
    IU923.light IU923.cp (fun p => p ∈ P) := ⟨field_proj h.1,field_proj h.2⟩

theorem integer_proj {A : Type} [Primcodable A] [Inhabited A] {P : A → Prop}
    {t : A × S → Prop} (ht : ComputablePred t)
    (e : ∀ a, P a ↔ ∃ z : X, ∀ n, t (a,pref z n)) :
    IU923.proj (fun a : A => fun _ => encode a) P := by
  have g : Sigma11 (fun j => P (decodeD j)) := by
    let p := fun (r : RealVar) (j : ℕ) => ∀ n, t (decodeD j,pref (IU923.tape 0 r) n)
    have hp : Ar p := by
      unfold p
      apply Ar.all
      exact ((Fn.lift (pr_decodeD.comp Primrec.fst).to_comp).pair
        ((pref_fn 0).sub Computable.snd)).subst (.atom ht)
    refine ⟨p,hp,fun j => (e _).trans ⟨?_,fun ⟨r,h⟩ => ⟨_,h⟩⟩⟩
    rintro ⟨z,hz⟩
    obtain ⟨r,hr⟩ := IU923.tape_surj (fun _ => z)
    exact ⟨r,fun n => by rw [hr 0]; exact hz n⟩
  exact ((IU923.proj_of_sigma11 g).comp encode).congr (fun a => by
    simp only [Function.comp_apply,decodeD_encode])

theorem cyl_eq (s : S) : IU923.cyl s = {x : X | pref x s.length = s} := by
  ext x
  change (∀ i : Fin s.length, x i = s.get i) ↔ pref x s.length = s
  rw [pref_word]
  constructor
  · intro h
    exact (congrArg List.ofFn (funext h)).trans (List.ofFn_get s)
  intro h i
  have eq := congrArg (fun a : S => a.getD i.val 0) h
  simpa [List.getD_eq_getElem?_getD,i.isLt,List.get_eq_getElem] using eq

theorem law_of_eff {μ : Measure X} (h : eff μ) : IU923.law μ := by
  obtain ⟨hμ,⟨t,ht,e⟩,⟨u,hu,f⟩⟩ := h
  have h' : IU923.light (fun k : K => fun _ => encode k) (Brief922.cut μ) :=
    ⟨integer_proj ht e,integer_proj hu f⟩
  exact ⟨hμ,h'.congr (by intro k; rw [cyl_eq]; rfl)⟩

theorem hyp_graph {y : X} (h : IU923.hyp y) :
    Sigma11 (fun i : ℕ => y i.unpair.1 = i.unpair.2) ∧
    Sigma11 (fun i : ℕ => ¬y i.unpair.1 = i.unpair.2) := by
  obtain ⟨t,ht⟩ := h.1
  let V (r : RealVar) := ∀ n, IU923.run t (pair (IU923.pre (IU923.tape 0 r) n)
    (IU923.pre (IU923.tape 1 r) n)) = 0
  have valid : Ar (fun r (_ : ℕ) => V r) := by
    unfold V
    apply Ar.all
    have code (k : ℕ) : Fn (fun r n => IU923.pre (IU923.tape k r) n) :=
      (IU923.word_fn (IU923.tape_fn k)).map Computable.encode
    have hp := (pair_fn (code 0) (code 1)).map (Primrec.nat_iff.mpr t.run_nat_primrec).to_comp
    exact (hp.sub Computable.snd).eq (.lift (Computable.const 0))
  have ex : ∃ r, V r := by
    obtain ⟨w,hw⟩ := (ht y).mp rfl
    obtain ⟨r,hr⟩ := IU923.tape_surj (fun i => if i = 0 then y else w)
    exact ⟨r,fun n => by rw [hr 0,hr 1]; exact hw n⟩
  obtain ⟨r,hr⟩ := ex
  have ey (a) (ha : V a) : IU923.tape 0 a = y := (ht _).mpr ⟨_,ha⟩
  have eq := ((IU923.tape_fn 0).sub pl.to_comp).eq (Fn.lift pr.to_comp)
  refine ⟨⟨_,valid.conj eq,fun i => ⟨fun f => ⟨r,hr,?_⟩,?_⟩⟩,
    ⟨_,valid.conj eq.neg,fun i => ⟨fun f => ⟨r,hr,?_⟩,?_⟩⟩⟩
  · rw [ey r hr]; exact f
  · rintro ⟨a,ha,g⟩; rw [ey a ha] at g; exact g
  · rw [ey r hr]; exact f
  · rintro ⟨a,ha,g⟩; rw [ey a ha] at g; exact g

theorem hyp_point {y : X} (h : IU923.hyp y) :
    TypicalConstantSelection.Hyperarithmetic y := by
  have convert {P : ℕ → Prop} (s : Sigma11 P) :
      Projection digitRead {k | P (pair k.1 k.2)} := by
    obtain ⟨_,ht,e⟩ := sigma_prefix s
    exact ⟨_,pre ht ((Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)).pair Primrec.snd),fun k => e (pair k.1 k.2)⟩
  obtain ⟨p,n⟩ := hyp_graph h
  exact ⟨by simpa only [unpair_pair] using convert p,
    by simpa only [unpair_pair] using convert n⟩

theorem cq_tags (q : Q) : IU923.cq q = tags q := by
  funext i
  unfold IU923.cq tags
  rcases q i.unpair.1 i.unpair.2 with _ | (_ | _) <;> rfl

theorem hyp_mask_iff (q : Q) :
    IU923.hyp (IU923.cq q) ↔ JPCube.Hyperarithmetic (mask q) := by
  refine ⟨fun h => ?_,IU923.hyp_cq_of_hyperarithmetic⟩
  rw [cq_tags] at h
  unfold JPCube.Hyperarithmetic graphTest
  simpa only [mask,tag_encode,tags] using hyp_graph h

end IU922
