import Fill922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open JPCube.Effective (Fn Ar RealVar rec_iff fetch fetch_comp hyper_of_history)
open Filter

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem fnIf {p : RealVar → α → Prop} [∀ a, DecidablePred (p a)] (hp : Ar p)
    {f g : RealVar → α → β} (hf : Fn f) (hg : Fn g) :
    Fn (fun a x => if p a x then f a x else g a x) := by
  have c := hp.sub (Computable.fst (β := β))
  exact ((c.conj hf.graph).disj (c.neg.conj hg.graph)).equiv fun a x => by
    by_cases h : p a x.1 <;> simp [h]

theorem pair_fn {f g : RealVar → α → ℕ} (hf : Fn f) (hg : Fn g) :
    Fn (fun a x => pair (f a x) (g a x)) :=
  hf.map₂ hg Primrec₂.natPair.to_comp

theorem cells_fn {q : RealVar → Q} (h : Fn (fun a => mask (q a)))
    {u v : RealVar → α → ℕ} (hu : Fn u) (hv : Fn v) :
    Fn (fun a x => q a (u a x) (v a x)) := by
  simpa only [mask,unpair_pair] using h.comp (pair_fn hu hv)

theorem count_rec (q : Q) (r c j : ℕ) :
    Nat.count (free q r c) j =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i n => if free q r c i then n+1 else n) j := by
  induction j with
  | zero => exact Nat.count_zero _
  | succ j ih =>
    rw [Nat.count_succ,ih]
    by_cases e : free q r c j <;> simp [e]

open Computable in
theorem count_fn {q : RealVar → Q} (h : Fn (fun a => mask (q a))) :
    Fn (fun a (x : ℕ × ℕ × ℕ) => Nat.count (free (q a) x.1 x.2.1) x.2.2) := by
  unfold Fn
  simp_rw [count_rec,rec_iff]
  apply Ar.ex
  apply Ar.conj
  · exact Ar.eq (fetch_comp.comp snd (const 0)) (const 0)
  apply Ar.conj
  · exact Ar.eq (fetch_comp.comp snd (snd.comp (snd.comp (fst.comp fst)))) (snd.comp fst)
  apply Ar.all
  apply Ar.imp
  · exact Ar.lt snd (snd.comp (snd.comp (fst.comp (fst.comp fst))))
  have next : Fn (fun a (z : (((ℕ × ℕ × ℕ) × ℕ) × List ℕ) × ℕ) =>
      if free (q a) z.1.1.1.1 z.1.1.1.2.1 z.2 then fetch z.1.2 z.2 + 1 else fetch z.1.2 z.2) := by
    apply fnIf
    · exact (cells_fn h (.lift (fst.comp (fst.comp (fst.comp fst))))
        (pair_fn (.lift (fst.comp (snd.comp (fst.comp (fst.comp fst))))) (.lift snd))).eq
          (.lift (const none))
    · exact .lift (Computable.succ.comp (fetch_comp.comp (snd.comp fst) snd))
    exact .lift (fetch_comp.comp (snd.comp fst) snd)
  exact next.eq (.lift (fetch_comp.comp (snd.comp fst) (Computable.succ.comp snd)))

theorem extend_fn {q p : RealVar → Q}
    (hq : Fn (fun a => mask (q a))) (hp : Fn (fun a => mask (p a))) :
    Fn (fun a => mask (extend (q a) (p a))) := by
  have j : Fn (fun a i => slot (q a) (left i) (right i)) :=
    pair_fn (.lift (pl.comp pr).to_comp)
      ((count_fn hq).sub (pl.pair ((pl.comp pr).pair (pr.comp pr))).to_comp)
  exact fnIf (hq.eq (.lift (Computable.const none)))
    (cells_fn hp (.lift pl.to_comp) j) hq

def asQ (f : ℕ → Option Bool) : Q := fun r k => f (pair r k)

theorem mask_asQ (f : ℕ → Option Bool) : mask (asQ f) = f := by
  funext i
  simp [mask,asQ]

theorem asQ_mask (q : Q) : asQ (mask q) = q := by
  funext r k
  simp [mask,asQ]

noncomputable def readQ (i : ℕ) (a : RealVar) := asQ (extract (slice a i))

theorem readQ_fn (i : ℕ) : Fn (fun a => mask (readQ i a)) := by
  simp only [readQ,mask_asQ]
  exact (ar_slice extract_fn.graph).sub ((Computable.const i).pair Computable.id)

theorem extend_hyp {q p : Q} (hq : JPCube.Hyperarithmetic (mask q))
    (hp : JPCube.Hyperarithmetic (mask p)) : JPCube.Hyperarithmetic (mask (extend q p)) := by
  obtain ⟨v,hv,⟨u,hu⟩,ev⟩ := hyp_oracle hq
  obtain ⟨w,hw,⟨z,hz⟩,ew⟩ := hyp_oracle hp
  let good (a : RealVar) := v (slice a 0) ∧ w (slice a 1)
  have g : Ar (fun a (_ : Unit) => good a) :=
    ((ar_slice hv).sub (Computable.const (0,()))).conj ((ar_slice hw).sub (Computable.const (1,())))
  refine hyper_of_history _ good g ?_ _ (extend_fn (q := readQ 0) (p := readQ 1)
    (readQ_fn 0) (readQ_fn 1)) ?_
  · let a : RealVar := fun n => if left n = 1 then u (right n) else z (right n)
    have e : slice a 0 = u := by funext n; simp [slice,a,left,right]
    have f : slice a 1 = z := by funext n; simp [slice,a,left,right]
    exact ⟨a,by unfold good; rw [e,f]; exact ⟨hu,hz⟩⟩
  · rintro a ⟨ha,hb⟩
    simp only [readQ,ev _ ha,ew _ hb,asQ_mask]

theorem refine_typical {q : Q} (hq : Condition q) (hh : JPCube.Hyperarithmetic (mask q))
    {P : W → X → Prop} (hi : ∀ x y, F x y → P x = P y)
    {a : X} (ha : TypicalConstantSelection.Hyperarithmetic a)
    (hp : TypicalConstantSelection.LightfaceDelta11 {z | P (fill q z.1) z.2})
    (hg : ∀ᶠ w in residual W, P (fill q w) a) :
    delta (fun _ y => a = y) ∧ ∃ s : Q, Condition s ∧ Below s q ∧
      JPCube.Hyperarithmetic (mask s) ∧ (∃ n, GraphCode n (tags s)) ∧
      ∀ w ∈ D s, P w a := by
  have h : TypicalConstantSelection.FieldInvariant TypicalConstantSelection.F
      {z | P (fill q z.1) z.2} := by
    intro x y he
    ext b
    change P (fill q x) b ↔ P (fill q y) b
    rw [hi _ _ ((fill_iff hq).mpr ((F_window x y).mpr he))]
  obtain ⟨p,cp,hp',_,g⟩ := typical_mask hp h ha hg
  have hs := extend_hyp hh hp'
  obtain ⟨_,_,hc⟩ := mask_indices hs
  refine ⟨point_delta ha,_,extend_condition hq cp,extend_below _ _,hs,⟨_,hc⟩,fun w hw => ?_⟩
  obtain ⟨v,hv,hf⟩ := saturation.mp hw
  rw [extend_cube hq] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  rw [hi _ _ hf]
  exact g u (saturation.mpr ⟨u,hu,F.refl _⟩)

end IU922
