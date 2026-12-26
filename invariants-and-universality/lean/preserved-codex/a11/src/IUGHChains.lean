import IUGHAna

/-! Finitary and countably infinite obstructions to small chain classes. -/
open Set MeasureTheory GH Function
namespace IUA11

variable {T X I : Type} [MeasurableSpace T] [StandardBorelSpace T]
  [MeasurableSpace X] [StandardBorelSpace X]

noncomputable def Links (G : SimpleGraph X) (r : ℕ) (S : Set X) :
    ℕ → X → X → Prop :=
  Nat.rec (motive := fun _ => X → X → Prop) (fun x z => x = z ∧ x ∈ S)
    (fun _ prev x z => ∃ y, prev x y ∧ Near G r y z ∧ z ∈ S)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem chain_iff (G : SimpleGraph X) (r : ℕ) (S : Set X) (x z : X) :
    F G r S x z ↔ ∃ n, Links G r S n x z := by
  constructor
  · intro h
    induction h with
    | start hx => exact ⟨0,rfl,hx⟩
    | step _ e hy ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,_,hn,e,hy⟩
  · rintro ⟨n,h⟩
    induction n generalizing z with
    | zero =>
      obtain ⟨rfl,hx⟩ := h
      exact F.start hx
    | succ n ih =>
      obtain ⟨y,h,e,hy⟩ := h
      exact (ih y h).step e hy

def Large (I : Type) (R : X → Prop) : Prop :=
  ∃ f : I → X, Injective f ∧ ∀ i, R (f i)

namespace AP

variable {H : T → SimpleGraph X} {S : T → Set X}
    (had : AP (fun p : T × X × X => (H p.1).Adj p.2.1 p.2.2))
    (hs : AP (fun p : T × X => p.2 ∈ S p.1))

include had in
theorem near (n : ℕ) : AP (fun p : T × X × X => Near (H p.1) n p.2.1 p.2.2) := by
  induction n with
  | zero =>
    simpa [Near] using
      (meas (measurable_snd.fst.eq measurable_snd.snd) :
        AP (fun p : T × X × X => p.2.1 = p.2.2))
  | succ n ih =>
    simp only [near_succ]
    refine (meas (measurable_snd.fst.eq measurable_snd.snd)).or (ex ?_)
    exact (had.pre (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      measurable_snd))).and (ih.pre (measurable_fst.fst.prodMk (measurable_snd.prodMk
        measurable_fst.snd.snd)))

include had hs in
theorem chain (r : ℕ) : AP (fun p : T × X × X => F (H p.1) r (S p.1) p.2.1 p.2.2) := by
  simp only [chain_iff]
  apply AP.some
  intro n
  induction n with
  | zero =>
    exact (meas (measurable_snd.fst.eq measurable_snd.snd)).and
      (hs.pre (measurable_fst.prodMk measurable_snd.fst))
  | succ n ih =>
    change AP (fun p : T × X × X => ∃ y,
      Links (H p.1) r (S p.1) n p.2.1 y ∧ Near (H p.1) r y p.2.2 ∧ p.2.2 ∈ S p.1)
    apply AP.ex
    exact (ih.pre (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      measurable_snd))).and (((near had r).pre (measurable_fst.fst.prodMk
        (measurable_snd.prodMk measurable_fst.snd.snd))).and
          (hs.pre (measurable_fst.fst.prodMk measurable_fst.snd.snd)))

theorem large (I : Type) [Countable I] {P : T → X → Prop}
    (h : AP (fun p : T × X => P p.1 p.2)) : AP (fun t => Large I (P t)) := by
  unfold Large
  apply AP.ex
  refine AP.and (meas ?_) (AP.all fun i => h.pre (measurable_fst.prodMk measurable_snd.eval))
  exact Measurable.forall fun i => Measurable.forall fun j =>
    ((measurable_snd.eval (a:=i)).eq (measurable_snd.eval (a:=j))).imp measurable_const

include had hs in
theorem bigChain (I : Type) [Countable I] (r : ℕ) :
    AP (fun t => ∃ x, Large I (F (H t) r (S t) x)) :=
  ex (large I ((chain had hs r).pre (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))))

end AP
end IUA11
