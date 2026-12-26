import Light922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open JPCube.Effective

def Chain (L : ℕ → Q) := ∀ i j, Below (L i) (L j) ∨ Below (L j) (L i)

def hole (L : ℕ → Q) (r m c j : ℕ) :=
  m ≤ j ∧ ∀ t ≤ m, L t r (column c j) = none

def ready (L : ℕ → Q) (r k i : ℕ) :=
  ∀ m < i, ∀ c ≤ m, ∃ j, column c j < k ∧ hole L r m c j

def offer (L : ℕ → Q) (r k : ℕ) (b : Option Bool) :=
  ∃ i, ready L r k i ∧ L i r k = b ∧ b ≠ none ∧ ∀ j < i, L j r k = none

noncomputable def lower (L : ℕ → Q) : Q := fun r k => least (offer L r k)

variable {L : ℕ → Q}

theorem strongest (h : Chain L) (m : ℕ) : ∃ t, ∀ i ≤ m, Below (L t) (L i) := by
  induction m with
  | zero =>
    refine ⟨0,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact Below.refl _
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    rcases h t (m+1) with g | g
    · exact ⟨t,fun i hi => (Nat.eq_or_lt_of_le hi).elim (fun e => e.symm ▸ g)
        (fun l => ht _ (Nat.le_of_lt_succ l))⟩
    · refine ⟨m+1,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | l
      · exact Below.refl _
      exact g.trans (ht _ (Nat.le_of_lt_succ l))

theorem row_bound (h : Chain L) (m r : ℕ) :
    ∃ t K, ∀ k ≥ K, ∀ i ≤ m, L i r k = none ∨ L t r k = L i r k := by
  obtain ⟨t,ht⟩ := strongest h m
  choose b hb using fun i : Fin (m+1) => ht i (Nat.le_of_lt_succ i.isLt) r
  obtain ⟨K,hK⟩ := Finite.exists_le b
  exact ⟨t,K,fun k hk i hi => hb ⟨i,Nat.lt_succ_of_le hi⟩ k ((hK _).trans hk)⟩

theorem holes (h : Chain L) (g : ∀ i, Condition (L i)) (r m c : ℕ) :
    ∃ j, hole L r m c j := by
  obtain ⟨t,K,ht⟩ := row_bound h m r
  obtain ⟨j,hj,hf⟩ := g t r c (max m K)
  refine ⟨j,le_of_max_le_left hj,fun i hi => ?_⟩
  rcases ht (column c j) ((le_of_max_le_right hj).trans (right_le_pair _ _)) i hi with e | e
  · exact e
  exact e.symm.trans hf

theorem eventually_ready (h : Chain L) (g : ∀ i, Condition (L i)) (r i : ℕ) :
    ∃ K, ∀ k ≥ K, ready L r k i := by
  choose j hj using holes h g r
  obtain ⟨K,hK⟩ := Finite.exists_le
    (fun p : Fin i × Fin i => column p.2 (j p.1 p.2))
  refine ⟨K+1, fun k hk m hm c hc => ⟨_,?_,hj m c⟩⟩
  exact lt_of_le_of_lt (hK (⟨m,hm⟩,⟨c,hc.trans_lt hm⟩)) hk

theorem lower_condition (h : Chain L) (g : ∀ i, Condition (L i)) :
    Condition (lower L) := by
  classical
  intro r c n
  let m := max c n
  have e := holes h g r m c
  let j := Nat.find e
  have hj : hole L r m c j := Nat.find_spec e
  refine ⟨j, (le_max_right _ _).trans hj.1, ?_⟩
  rcases (least_iff (offer L r (column c j)) (lower L r (column c j))).mp rfl with s | s
  · obtain ⟨i,hi,he,hne,_⟩ := s.1
    by_cases l : i ≤ m
    · exact he.symm.trans (hj.2 _ l)
    obtain ⟨d,hd,hd'⟩ := hi m (lt_of_not_ge l) c (le_max_left _ _)
    have mono : StrictMono (column c) := fun _ _ l => pair_lt_pair_right c l
    exact (not_le_of_gt hd (mono.monotone (Nat.find_min' e hd'))).elim
  exact s.2.symm

theorem lower_below (h : Chain L) (g : ∀ i, Condition (L i)) (i : ℕ) :
    Below (lower L) (L i) := by
  classical
  intro r
  obtain ⟨K,hK⟩ := eventually_ready h g r i
  obtain ⟨t,M,ht⟩ := row_bound h i r
  refine ⟨max K M,fun k hk => ?_⟩
  by_cases h0 : L i r k = none
  · exact .inl h0
  have e : ∃ j, L j r k ≠ none := ⟨i,h0⟩
  let j := Nat.find e
  have hji : j ≤ i := Nat.find_min' e h0
  have hj : L j r k ≠ none := Nat.find_spec e
  have ho : offer L r k (L j r k) :=
    ⟨j,fun m hm => hK k (le_of_max_le_left hk) m (hm.trans_le hji),rfl,hj,
      fun u hu => not_not.mp (Nat.find_min e hu)⟩
  obtain ⟨u,_,hu,hn,ha⟩ := least_spec (show ∃ b, offer L r k b from ⟨_,ho⟩)
  have hui : u ≤ i := le_of_not_gt (fun l => h0 (ha i l))
  specialize ht k (le_of_max_le_right hk)
  exact .inr (hu.symm.trans (((ht u hui).resolve_left (fun h => hn (hu.symm.trans h))).symm.trans
    ((ht i le_rfl).resolve_left h0)))


def mask (q : Q) (n : ℕ) := q n.unpair.1 n.unpair.2
def bank (L : ℕ → Q) (n : ℕ) := mask (L n.unpair.1) n.unpair.2

def slice (a : RealVar) (i : ℕ) : RealVar := fun n => a (pair (i+1) n)

open Computable in
theorem ar_slice {α : Type} [Primcodable α] {p : RealVar → α → Prop} (h : Ar p) :
    Ar (fun a (x : ℕ × α) => p (slice a x.1) x.2) := by
  induction h with
  | atom h => exact (Ar.atom h).sub snd
  | read h =>
    exact Ar.read (Primrec₂.natPair.to_comp.comp (succ.comp fst) (h.comp snd))
  | neg _ ih => exact ih.neg
  | conj _ _ i j => exact i.conj j
  | ex _ ih =>
    apply Ar.ex
    exact ih.sub ((fst.comp fst).pair ((snd.comp fst).pair snd))
  | sub _ h ih => exact ih.sub (fst.pair (h.comp snd))

def bankWitness (p t : RealVar → ℕ → Prop) (a : RealVar) :=
  ∀ n, (a (pair 0 n) ∧ p (slice a n) n) ∨ (¬a (pair 0 n) ∧ t (slice a n) n)

noncomputable def extract (a : RealVar) (i : ℕ) : Option Bool :=
  least (fun b => a (pair 0 (pair i (Encodable.encode b))))

open Computable in
theorem hyp_oracle {f : ℕ → Option Bool} (h : JPCube.Hyperarithmetic f) :
    ∃ v : RealVar → Prop, Ar (fun r (_ : Unit) => v r) ∧ (∃ r, v r) ∧
    ∀ r, v r → extract r = f := by
  obtain ⟨⟨p,hp,ep⟩,⟨t,ht,et⟩⟩ := h
  refine ⟨bankWitness p t,?_,?_,?_⟩
  · unfold bankWitness
    apply Ar.all
    have a : Ar (fun r (x : Unit × ℕ) => r (pair 0 x.2)) :=
      Ar.read (Primrec₂.natPair.to_comp.comp (const _) snd)
    exact (a.conj ((ar_slice hp).sub (snd.pair snd))).disj
      (a.neg.conj ((ar_slice ht).sub (snd.pair snd)))
  · have e (n : ℕ) : ∃ s, (graphTest f n ∧ p s n) ∨ (¬graphTest f n ∧ t s n) := by
      by_cases hn : graphTest f n
      · obtain ⟨s,g⟩ := (ep n).mp hn
        exact ⟨s,.inl ⟨hn,g⟩⟩
      obtain ⟨s,g⟩ := (et n).mp hn
      exact ⟨s,.inr ⟨hn,g⟩⟩
    choose s hs using e
    let a : RealVar := fun k => Nat.casesOn k.unpair.1 (graphTest f) s k.unpair.2
    have a0 (n : ℕ) : a (pair 0 n) = graphTest f n := by simp [a]
    have a1 (n : ℕ) : slice a n = s n := by funext i; simp [a,slice]
    exact ⟨a,fun n => by rw [a0,a1]; exact hs n⟩
  · intro a ha
    have e (n : ℕ) : a (pair 0 n) ↔ graphTest f n := by
      rcases ha n with ⟨u,v⟩ | ⟨u,v⟩
      · exact iff_of_true u ((ep n).mpr ⟨_,v⟩)
      exact iff_of_false u ((et n).mpr ⟨_,v⟩)
    funext n
    have he (b : Option Bool) :
        a (pair 0 (pair n (Encodable.encode b))) ↔ f n = b := by
      simp [e,graphTest,Encodable.encode_injective.eq_iff]
    exact ((he _).mp (least_spec (p := fun b => a (pair 0 (pair n (Encodable.encode b))))
      ⟨f n,(he _).mpr rfl⟩)).symm

open Computable in
theorem extract_fn : Fn extract := by
  unfold extract
  apply Fn.least
  exact Ar.read (Primrec₂.natPair.to_comp.comp (const _)
    (Primrec₂.natPair.to_comp.comp fst (Computable.encode.comp snd)))

def fromBank (f : ℕ → Option Bool) (i r k : ℕ) := f (pair i (pair r k))

theorem from_bank (L : ℕ → Q) : fromBank (bank L) = L := by
  funext i r k
  simp [fromBank,bank,mask]

open Computable in
theorem lower_fn : Fn (fun a => mask (lower (fromBank (extract a)))) := by
  unfold mask lower
  apply Fn.least
  unfold offer
  apply Ar.ex
  let pn := Primrec₂.natPair.to_comp
  have rd {α : Type} [Primcodable α] {i r k : α → ℕ}
      (hi : Computable i) (hr : Computable r) (hk : Computable k) :
      Fn (fun a x => fromBank (extract a) (i x) (r x) (k x)) :=
    extract_fn.sub (pn.comp hi (pn.comp hr hk))
  apply Ar.conj
  · unfold ready
    apply Ar.all
    apply Ar.imp
    · exact Ar.lt snd (snd.comp fst)
    apply Ar.all
    apply Ar.imp
    · exact Ar.le snd (snd.comp fst)
    apply Ar.ex
    apply Ar.conj
    · exact Ar.lt (pn.comp (snd.comp fst) snd)
        ((Computable.snd.comp Computable.unpair).comp
          (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
    unfold hole
    apply Ar.conj
    · exact Ar.le (snd.comp (fst.comp fst)) snd
    apply Ar.all
    apply Ar.imp
    · exact Ar.le snd (snd.comp (fst.comp (fst.comp fst)))
    exact (rd snd ((fst.comp Computable.unpair).comp
      (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
      (pn.comp (snd.comp (fst.comp fst)) (snd.comp fst))).eq (.lift (const none))
  apply Ar.conj
  · exact (rd snd ((fst.comp Computable.unpair).comp (fst.comp fst))
      ((snd.comp Computable.unpair).comp (fst.comp fst))).eq (.lift (snd.comp fst))
  apply Ar.conj
  · exact (Ar.eq (snd.comp fst) (const none)).neg
  apply Ar.all
  apply Ar.imp
  · exact Ar.lt snd (snd.comp fst)
  exact (rd snd ((fst.comp Computable.unpair).comp (fst.comp (fst.comp fst)))
    ((snd.comp Computable.unpair).comp (fst.comp (fst.comp fst)))).eq (.lift (const none))

theorem lower_hyp (h : JPCube.Hyperarithmetic (bank L)) :
    JPCube.Hyperarithmetic (mask (lower L)) := by
  obtain ⟨v,hv,he,hu⟩ := hyp_oracle h
  refine hyper_of_history _ v hv he _ lower_fn (fun a ha => ?_)
  rw [hu a ha,from_bank]

end IU922
