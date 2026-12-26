import IU923CategoryCode
import IU923Word
import IU923Trees
import IU923Arith
import IU491Opens

/-! A uniform effective nonmeagreness test for analytic horizontal sections. -/
open InvariantsUniversality.JPCube.Effective
namespace IU923.CategoryCode
open Computable
variable {α : Type} [Primcodable α] {d y : RealVar → B}

theorem ar_listed (hd : Fn d) {s : α → List ℕ} {u : α → List Bool}
    (hs : Computable s) (hu : Computable u) : Ar (fun r a => Listed (d r) (s a) (u a)) :=
  (hd.sub (Computable.encode.comp (hs.pair hu))).eq (.lift (const 1))

theorem ar_code (hd : Fn d) : Ar (fun r (_ : ℕ) => Code (d r)) := by
  have h (z : B) : Code z ↔
      (∃ u, Listed z [] u) ∧
      (∀ s i u, Listed z (s ++ [i]) u → ∃ v, v <+: u ∧ Listed z s v) ∧
      (∀ s u, Listed z s u → ∀ v, u <+: v → ∃ i w, v <+: w ∧ Listed z (s ++ [i]) w) :=
    ⟨fun a => ⟨a.root, a.nested, a.dense⟩, fun a => ⟨a.1, a.2.1, a.2.2⟩⟩
  simp_rw [h]
  apply Ar.conj
  · apply Ar.ex
    exact ar_listed hd (const []) snd
  apply Ar.conj
  · apply Ar.all
    apply Ar.all
    apply Ar.all
    apply Ar.imp
    · exact ar_listed hd (list_append.comp (snd.comp (fst.comp fst))
        (list_cons.comp (snd.comp fst) (const []))) snd
    apply Ar.ex
    exact (Ar.pref snd (snd.comp fst)).conj
      (ar_listed hd (snd.comp (fst.comp (fst.comp fst))) snd)
  · apply Ar.all
    apply Ar.all
    apply Ar.imp
    · exact ar_listed hd (snd.comp fst) snd
    apply Ar.all
    apply Ar.imp
    · exact Ar.pref (snd.comp fst) snd
    apply Ar.ex
    apply Ar.ex
    exact (Ar.pref (snd.comp (fst.comp fst)) snd).conj
      (ar_listed hd (list_append.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))
        (list_cons.comp (snd.comp fst) (const []))) snd)

def zipped (p : List Bool × List ℕ) : List ℕ :=
  (List.range p.2.length).map (fun i => Nat.pair (p.1[i]?.getD false).toNat (p.2[i]?.getD 0))

theorem zipped_prim : Primrec zipped := by
  open Primrec in
    exact Primrec.list_map (list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec₂.natPair.comp
        ((dom_bool Bool.toNat).comp (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (Primrec.const false)))
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const 0))).to₂

theorem zipped_word (x : B) (v : List Bool) (n : ℕ) :
    zipped (v, List.ofFn (fun j : Fin n => x j)) =
    List.ofFn (fun j : Fin n => Nat.pair (v[j.val]?.getD false).toNat (x j)) := by
  apply List.ext_getElem
  · simp [zipped]
  · intro i _ hi
    have hi' : i < n := by simpa using hi
    simp [zipped, hi']

theorem ar_finite (t : PR) (hy : Fn y) {s : α → List ℕ} {v : α → List Bool}
    (hs : Computable s) (hv : Computable v) :
    Ar (fun r a => FiniteTest t (y r) (s a) (v a)) := by
  have h := (((Fn.lift hv).pair ((word_fn hy).sub (list_length.comp hs))).map
    zipped_prim.to_comp).map Computable.encode
  have h' := ((h.map₂ (.lift (Computable.encode.comp hs)) Primrec₂.natPair.to_comp).map
    (Primrec.nat_iff.mpr t.run_nat_primrec).to_comp).eq (.lift (const 0))
  apply h'.equiv
  intro r a
  simp only [FiniteTest, zipped_word]

theorem ar_certificate (t : PR) (hy : Fn y) (hd : Fn d) :
    Ar (fun r (_ : ℕ) => Certificate t (y r) (d r)) := by
  apply Ar.conj (ar_code hd)
  apply Ar.all
  apply Ar.all
  apply Ar.imp
  · exact ar_listed hd (snd.comp fst) snd
  apply Ar.all
  apply Ar.imp
  · exact Ar.pref (snd.comp fst) snd
  apply Ar.imp
  · exact Ar.eq (list_length.comp snd) (Primrec.nat_max.to_comp.comp
      (list_length.comp (snd.comp fst)) (list_length.comp (snd.comp (fst.comp fst))))
  exact ar_finite t hy (snd.comp (fst.comp fst)) snd

end IU923.CategoryCode

namespace IU923
open CategoryCode

theorem proj_nonmeagre {P : W → Set B} (h : proj cp (fun p => p.2 ∈ P p.1)) :
    proj id (fun y => ¬ IsMeagre {x | y ∈ P x}) := by
  obtain ⟨t, ht⟩ := nonmeagre_field_iff h
  refine (proj_of_ar (ar_certificate t (tape_fn 0) (tape_fn 1)) (tape_fn 0)).congr ?_
  intro y
  rw [ht]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_,hr⟩
  · rintro ⟨w,hw⟩
    obtain ⟨r,hr⟩ := tape_surj (fun n => if n = 0 then y else w)
    exact ⟨r, by simpa [hr] using hw, by simp [hr]⟩

end IU923
