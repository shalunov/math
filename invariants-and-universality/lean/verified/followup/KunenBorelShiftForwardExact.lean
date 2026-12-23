module
public import KunenBorelCatalogDiagonalExact

@[expose] public section
namespace InvariantsUniversality.KunenBorel
open scoped Classical Cardinal
noncomputable section

def BorelOperationUniversal (A : Type) (f : Cantor × Cantor → Cantor) : Prop :=
  ∀ (Z : Type), Cardinal.mk Z ≤ Cardinal.mk A → ∀ b : Z × Z → Z,
    ∃ e : Z ↪ Cantor, ∀ x y, f (e x,e y) = e (b (x,y))

def packPair (p q : Cantor) : Cantor := cantorJoin (fun n => if n=0 then p else q)

@[simp] theorem packPair_zero (p q : Cantor) : cantorRow (packPair p q) 0 = p := by
  simp [packPair]

@[simp] theorem packPair_one (p q : Cantor) : cantorRow (packPair p q) 1 = q := by
  simp [packPair]

theorem cantorJoin_measurable : Measurable cantorJoin :=
  Measurable.of_eval (fun i => (measurable_pi_apply (Nat.unpair i).2).comp
    (measurable_pi_apply (Nat.unpair i).1))

def realDecoder (R : Set (Cantor×Cantor)) (x y : Cantor) : Cantor := fun n =>
  decide ((cantorRow (cantorRow x 0) n,cantorRow (cantorRow y 1) n) ∈ R)

theorem realDecoder_measurable (R : Set (Cantor×Cantor)) (hm : MeasurableSet R) :
    Measurable (fun z : Cantor×Cantor => realDecoder R z.1 z.2) := by
  apply Measurable.of_eval
  intro n
  have h : MeasurableSet {z : Cantor×Cantor |
      (cantorRow (cantorRow z.1 0) n,cantorRow (cantorRow z.2 1) n) ∈ R} :=
    ((((cantorRow_measurable n).comp (cantorRow_measurable 0)).comp measurable_fst).prodMk
      (((cantorRow_measurable n).comp (cantorRow_measurable 1)).comp measurable_snd)) hm
  let s := {z : Cantor×Cantor | (cantorRow (cantorRow z.1 0) n,cantorRow (cantorRow z.2 1) n) ∈ R}
  have he : (fun z : Cantor×Cantor => realDecoder R z.1 z.2 n) = fun z =>
      if z ∈ s then true else false := by
    funext z
    by_cases h : z ∈ s <;> simp [realDecoder,s] at h ⊢
  rw [he]
  exact Measurable.ite h measurable_const measurable_const

theorem realDecoder_factors {A : Type} {R : Set (Cantor×Cantor)} (h : Decoder A R)
    (g : A×A → Cantor) :
    ∃ s : A → Cantor, ∀ x y, realDecoder R (s x) (s y) = g (x,y) := by
  have e (n : ℕ) := h {z | g z n = true}
  choose p q hx using e
  let s (a : A) := packPair (cantorJoin (fun n => p n a)) (cantorJoin (fun n => q n a))
  refine ⟨s,fun x y => ?_⟩
  funext n
  change decide ((cantorRow (cantorRow (s x) 0) n,cantorRow (cantorRow (s y) 1) n) ∈ R) =
    g (x,y) n
  simp only [s,packPair_zero,packPair_one,cantorRow_join]
  have hh : (p n x,q n y) ∈ R ↔ g (x,y) n = true := hx n x y
  cases e : g (x,y) n with
  | false =>
    exact @decide_eq_false ((p n x,q n y) ∈ R) (Classical.propDecidable _) (fun he => by
      have h := hh.mp he
      simp [e] at h)
  | true => exact @decide_eq_true ((p n x,q n y) ∈ R) (Classical.propDecidable _) (hh.mpr e)

def liftSequence {A : Type} (R : Set (Cantor×Cantor)) (h : Decoder A R)
    (b : A×A → A) (i : A ↪ Cantor) : ℕ → A → Cantor
  | 0 => i
  | n+1 => (realDecoder_factors h (fun z => liftSequence R h b i n (b z))).choose

theorem liftSequence_step {A : Type} (R : Set (Cantor×Cantor)) (h : Decoder A R)
    (b : A×A → A) (i : A ↪ Cantor) (n : ℕ) (x y : A) :
    realDecoder R (liftSequence R h b i (n+1) x) (liftSequence R h b i (n+1) y) =
      liftSequence R h b i n (b (x,y)) :=
  (realDecoder_factors h (fun z => liftSequence R h b i n (b z))).choose_spec x y

def shiftOperation (R : Set (Cantor×Cantor)) (z : Cantor×Cantor) : Cantor :=
  cantorJoin (fun n => realDecoder R (cantorRow z.1 (n+1)) (cantorRow z.2 (n+1)))

theorem shiftOperation_measurable (R : Set (Cantor×Cantor)) (hm : MeasurableSet R) :
    Measurable (shiftOperation R) := cantorJoin_measurable.comp (Measurable.of_eval (fun n =>
      (realDecoder_measurable R hm).comp (((cantorRow_measurable (n+1)).comp measurable_fst).prodMk
        ((cantorRow_measurable (n+1)).comp measurable_snd))))

theorem shiftOperation_embedding {A : Type} {R : Set (Cantor×Cantor)} (h : Decoder A R)
    (b : A×A → A) (i : A ↪ Cantor) :
    ∃ e : A ↪ Cantor, ∀ x y, shiftOperation R (e x,e y) = e (b (x,y)) := by
  let e (x : A) := cantorJoin (fun n => liftSequence R h b i n x)
  refine ⟨⟨e,fun x y he => ?_⟩,fun x y => ?_⟩
  · apply i.injective
    have h := congrArg (fun u => cantorRow u 0) he
    simpa only [e,cantorRow_join,liftSequence] using h
  · change shiftOperation R (e x,e y) = e (b (x,y))
    unfold shiftOperation e
    simp only [cantorRow_join,liftSequence_step]

theorem decoder_restrict {A Z : Type} {R : Set (Cantor×Cantor)} (h : Decoder A R) (e : Z ↪ A) :
    Decoder Z R := by
  intro S
  let T := (fun z : Z×Z => (e z.1,e z.2)) '' S
  obtain ⟨p,q,hpq⟩ := h T
  refine ⟨p ∘ e,q ∘ e, fun x y => (hpq _ _).trans ?_⟩
  constructor
  · rintro ⟨⟨u,v⟩,h,eq⟩
    have eu : u=x := e.injective (congrArg Prod.fst eq)
    have ev : v=y := e.injective (congrArg Prod.snd eq)
    rwa [eu,ev] at h
  · exact fun h => ⟨(x,y),h,rfl⟩

theorem shift_kunen_forward (A : Type) (hAc : Cardinal.mk A ≤ Cardinal.continuum) (hK : Kunen A) :
    ∃ f : Cantor × Cantor → Cantor, Measurable f ∧ BorelOperationUniversal A f := by
  obtain ⟨R,hm,hR⟩ := kunen_single_decoder A hK
  refine ⟨shiftOperation R,shiftOperation_measurable R hm,fun Z hZA b => ?_⟩
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hZA
  obtain ⟨i⟩ := (Cardinal.le_def Z Cantor).mp (by rw [cantor_cardinal]; exact hZA.trans hAc)
  exact shiftOperation_embedding (decoder_restrict hR e) b i

end
end InvariantsUniversality.KunenBorel
#print axioms InvariantsUniversality.KunenBorel.shift_kunen_forward
