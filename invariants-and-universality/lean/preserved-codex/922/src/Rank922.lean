import Compact922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Compact

open TypicalConstantSelection (Tree Duo body Safe Realized trace2 Allowed Next RankIndex Rules
  Viable State Accept Grows decodeD decodeD_encode pr_decodeD cp_grows pr_query pr_cut pr_row)
open JPCube.Effective (Ar Fn RealVar)
open Encodable (encode)
open Computable

variable {α : Type} [Primcodable α] {T V : RealVar → Tree}

theorem project_all {F : RealVar → X} (hf : Fn F) {P : RealVar → α → Prop} (hp : Ar P) :
    IU923.proj id (fun x => ∀ a, ∃ s, F s = x ∧ P s a) := by
  let g (s : RealVar) (a : α) := slice s (encode a)
  have h : Ar (fun s (_ : ℕ) => ∀ a, F (g s a) = IU923.tape 0 s ∧ P (g s a) a) := by
    apply Ar.all
    apply Ar.conj
    · simp only [funext_iff]
      apply Ar.all
      have f : Fn (fun s (z : (ℕ × α) × ℕ) => F (g s z.1.2) z.2) :=
        (ar_slice hf.graph).sub
          ((Computable.encode.comp (snd.comp (fst.comp fst))).pair ((snd.comp fst).pair snd))
      exact f.eq ((IU923.tape_fn 0).sub snd)
    exact (ar_slice hp).sub ((Computable.encode.comp snd).pair snd)
  refine (IU923.proj_of_ar h (IU923.tape_fn 0)).congr (fun x => ?_)
  constructor
  · rintro ⟨s,hs,rfl⟩ a
    exact ⟨_,hs a⟩
  intro hx
  choose r hr using hx
  let f := Function.extend encode r (fun _ _ => False)
  obtain ⟨u,hu⟩ := IU923.tape_surj (fun _ => x)
  let s : RealVar := fun j => Nat.casesOn j.unpair.1 (fun i => u (pair 0 i)) f j.unpair.2
  have e : IU923.tape 0 s = x := by
    refine Eq.trans ?_ (hu 0)
    funext i
    simp [IU923.tape,s,Encodable.encode_prod_val]
  have a (b : α) : g s b = r b := by
    funext i
    simp [g,slice,s,f,Encodable.encode_injective.extend_apply]
  exact ⟨s,fun b => by rw [e,a]; exact hr b,e⟩

theorem acceptAr (h : Ar V) : Ar (fun r (p : ℕ × Duo × ℕ) =>
    Accept (V r) p.1 p.2.1 p.2.2) := by
  have m : Primrec (fun p : ℕ × Duo × ℕ => p.1) := Primrec.fst
  have y : Primrec (fun p : ℕ × Duo × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have j : Primrec (fun p : ℕ × Duo × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have q := pr_query m y j
  have e := Ar.eq m.to_comp (const 0)
  exact (e.imp (h.sub (pr_cut y j).to_comp)).conj (e.neg.imp
    ((Ar.eq (list_length.comp q.to_comp) m.to_comp).conj
      (Ar.le j.to_comp ((Primrec.list_getD 0).comp q
        (Primrec.nat_sub.comp m (Primrec.const 1))).to_comp)))

theorem validAr (h : Ar T) {a b s : α → S} {p : α → Duo} (ha : Primrec a)
    (hb : Primrec b) (hs : Primrec s) (hp : Primrec p) :
    Ar (fun r i => TypicalConstantSelection.Valid (T r) (a i) (b i) (s i) (p i)) := by
  have l := Primrec.list_length.comp (Primrec.fst.comp hp)
  have e {u v : α → S} (hu : Primrec u) (hv : Primrec v) :
      Ar (fun _ i => (u i).length ≤ (p i).1.length → (v i).take (u i).length = u i) :=
    (Ar.le (list_length.comp hu.to_comp) l.to_comp).imp
      (Ar.eq (Primrec.list_take.to_comp.comp (list_length.comp hu.to_comp) hv.to_comp) hu.to_comp)
  apply (e ha (Primrec.fst.comp hp)).conj
  apply (e hb (Primrec.snd.comp hp)).conj
  apply (e hs (Primrec.fst.comp hp)).conj
  apply Ar.all
  exact (Ar.lt snd (succ.comp (l.to_comp.comp fst))).imp
    (h.sub (pr_cut (hp.comp Primrec.fst) Primrec.snd).to_comp)

theorem nextAr (ht : Ar T) (hv : Ar V) :
    Ar (fun r (p : Duo × State × State) => Next (T r) (V r) p.1.1 p.1.2 p.2.1 p.2.2) := by
  have u : Primrec (fun p : Duo × State × State => p.1) := Primrec.fst
  have b : Primrec (fun p : Duo × State × State => p.2.1) := Primrec.fst.comp Primrec.snd
  have a : Primrec (fun p : Duo × State × State => p.2.2) := Primrec.snd.comp Primrec.snd
  have t := Primrec.fst.comp (Primrec.snd.comp b)
  apply (Ar.eq (fst.comp b.to_comp) (fst.comp a.to_comp)).conj
  apply (Ar.atom (cp_grows (Primrec.fst.comp (Primrec.snd.comp a)) t)).conj
  apply Ar.all
  apply (Ar.lt snd (list_length.comp (fst.comp (t.to_comp.comp fst)))).imp
  have m := (Primrec.fst.comp b).comp (Primrec.fst (β := ℕ))
  have j := t.comp (Primrec.fst (β := ℕ))
  apply ((acceptAr hv).sub (m.pair (j.pair Primrec.snd)).to_comp).conj
  have y := pr_row (b.comp (Primrec.fst (β := ℕ))) Primrec.snd
  apply (Ar.atom (cp_grows (pr_row (a.comp Primrec.fst) Primrec.snd) y)).conj
  exact validAr ht ((Primrec.fst.comp u).comp Primrec.fst)
    ((Primrec.snd.comp u).comp Primrec.fst) (pr_query m j Primrec.snd) y

theorem rulesAr (ht : Ar T) (hv : Ar V) {R : RealVar → RankIndex → Prop} (hr : Ar R) :
    Ar (fun r (p : Duo) => Rules (T r) (V r) p.1 p.2 (R r)) := by
  unfold Rules
  apply Ar.all
  apply Ar.all
  apply Ar.all
  apply (hr.sub ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))).iff
  apply Ar.ex
  apply (Ar.atom (cp_grows (Primrec.snd.comp Primrec.fst) Primrec.snd)).conj
  apply (validAr ht (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
    (Primrec.fst.comp Primrec.fst)))) (Primrec.snd.comp (Primrec.fst.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).conj
  apply Ar.all
  exact ((nextAr ht hv).sub ((fst.comp (fst.comp (fst.comp (fst.comp fst)))).pair
    (snd.pair (snd.comp (fst.comp (fst.comp (fst.comp fst))))))).imp
    (hr.sub (snd.pair ((snd.comp (fst.comp (fst.comp fst))).pair (snd.comp fst))))

theorem viableAr {R : RealVar → RankIndex → Prop} (hr : Ar R) :
    Ar (fun r (_ : Duo) => Viable (Allowed (R r)) []) := by
  unfold Viable TypicalConstantSelection.InTree Allowed
  apply Ar.all
  apply Ar.ex
  apply (Ar.atom (TypicalConstantSelection.cp_prefix (Primrec.const []) Primrec.snd)).conj
  apply (Ar.le (snd.comp fst) (list_length.comp snd)).conj
  apply Ar.all
  apply (Ar.le snd (list_length.comp (snd.comp fst))).imp
  apply Ar.all
  exact hr.sub ((snd.pair (const (([],[]),[]))).pair
    ((Primrec.list_take.to_comp.comp (snd.comp fst)
      (snd.comp (fst.comp fst))).pair (const ([],[]))))

def loss (U N : Tree) (s : X) (a : Duo) :=
  (∀ i, Next U N a.1 a.2 (decodeD (s (i+1))) (decodeD (s i))) ∨
    (Rules U N a.1 a.2 (TypicalConstantSelection.bit s) ∧
      ¬Viable (Allowed (TypicalConstantSelection.bit s)) [])

theorem lossAr (ht : Ar T) (hv : Ar V) :
    Ar (fun r => loss (T r) (V r) (IU923.tape 1 r)) := by
  have hr : Ar (fun r => TypicalConstantSelection.bit (IU923.tape 1 r)) :=
    ((IU923.tape_fn 1).sub Computable.encode).eq (.lift (const 0))
  unfold loss
  apply Ar.disj
  · apply Ar.all
    have f : Fn (fun r i => decodeD (α := State) (IU923.tape 1 r i)) :=
      (IU923.tape_fn 1).map pr_decodeD.to_comp
    exact ((Fn.lift fst).pair ((f.sub (succ.comp snd)).pair (f.sub snd))).subst (nextAr ht hv)
  exact (rulesAr ht hv hr).conj (viableAr hr).neg

theorem no_point {U N : X → Tree} (hu : Ar (fun r => U (IU923.tape 0 r)))
    (hn : Ar (fun r => N (IU923.tape 0 r))) :
    IU923.proj id (fun x => ¬inhabitedTest (U x) (N x)) := by
  refine (project_all (IU923.tape_fn 0) (lossAr hu hn)).congr (fun x => ?_)
  constructor
  · rintro g ⟨u,v,wf,h⟩
    obtain ⟨r,rfl,p⟩ := g (u,v)
    rcases p with f | ⟨e,d⟩
    · rw [wellFounded_iff_isEmpty_descending_chain] at wf
      exact wf.false ⟨fun i => decodeD (IU923.tape 1 r i),f⟩
    exact d (h _ e)
  intro g a
  have h : ∃ s, loss (U x) (N x) s a := by
    by_cases wf : WellFounded (Next (U x) (N x) a.1 a.2)
    · have nh : ¬∀ R, Rules (U x) (N x) a.1 a.2 R → Viable (Allowed R) [] :=
        fun l => g ⟨_,_,wf,l⟩
      obtain ⟨R,hR⟩ := not_forall.mp nh
      obtain ⟨s,rfl⟩ := TypicalConstantSelection.bit_encoding R
      exact ⟨s,.inr (not_imp.mp hR)⟩
    rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff] at wf
    obtain ⟨⟨f,hf⟩⟩ := wf
    exact ⟨fun i => encode (f i),.inl fun i => by simp only [decodeD_encode]; exact hf i⟩
  obtain ⟨s,hs⟩ := h
  obtain ⟨r,hr⟩ := IU923.tape_surj (fun i => if i = 0 then x else s)
  exact ⟨r,hr 0,by rw [hr 0,hr 1]; exact hs⟩

end Compact
end IU922
