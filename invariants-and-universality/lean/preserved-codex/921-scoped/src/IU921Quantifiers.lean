import IU921Oracle

open Primrec Set
namespace InvariantsUniversality.TypicalConstantSelection

variable {α β : Type} [Primcodable α] [Primcodable β]

def pos (k i : ℕ) := Encodable.encode (k,i)
def column (w : Word) (k n : ℕ) : Word := (List.range n).map fun i => w.getD (pos k i) 0
def Fits (w : Word) (k n : ℕ) := ∀ i < n, pos k i < w.length

theorem pr_pos : Primrec₂ pos := (Primrec.encode.comp (fst.pair snd)).to₂

theorem pr_column {w : α → Word} {k n : α → ℕ}
    (hw : Primrec w) (hk : Primrec k) (hn : Primrec n) :
    Primrec fun a => column (w a) (k a) (n a) :=
  list_map (list_range.comp hn)
    ((list_getD 0).comp (hw.comp fst) (pr_pos.comp (hk.comp fst) snd)).to₂

theorem cp_fits {w : α → Word} {k n : α → ℕ}
    (hw : Primrec w) (hk : Primrec k) (hn : Primrec n) :
    ComputablePred fun a => Fits (w a) (k a) (n a) := by
  apply cp_ball hn
  exact (nat_lt.comp (pr_pos.comp (hk.comp fst) snd)
    (list_length.comp (hw.comp fst))).computablePred

theorem column_pref (w : Baire) {m k n : ℕ} (h : Fits (pref w m) k n) :
    column (pref w m) k n = pref (fun i => w (pos k i)) n := by
  apply List.ext_getElem (by simp [column])
  intro i hi _
  have hh := h i (by simpa [column] using hi)
  simp only [column,List.getElem_map,List.getElem_range,List.getD_eq_getElem _ _ hh,pget]

theorem cert_all [Inhabited β] {r : Baire → α → β → Prop}
    (h : Cert fun f (z : α × β) => r f z.1 z.2) : Cert fun f x => ∀ b, r f x b := by
  obtain ⟨T,ht,he⟩ := h
  let test := fun z : α × Word × Word => ∀ k < z.2.2.length, ∀ n < z.2.2.length,
    Fits z.2.2 k n → T ((z.1,decodeD k),z.2.1.take n,column z.2.2 k n)
  refine ⟨test,?_,fun f x => ?_⟩
  · apply cp_ball (list_length.comp (snd.comp snd))
    apply cp_ball (list_length.comp (snd.comp (snd.comp fst)))
    have w : Primrec (fun z : ((α × Word × Word) × ℕ) × ℕ => z.1.1.2.2) :=
      snd.comp (snd.comp (fst.comp fst))
    apply cp_imp (cp_fits w (snd.comp fst) snd)
    exact cp_comp ht (((fst.comp (fst.comp fst)).pair (pr_decodeD.comp (snd.comp fst))).pair
      ((list_take.comp snd (fst.comp (snd.comp (fst.comp fst)))).pair
      (pr_column w (snd.comp fst) snd)))
  · constructor
    · intro a
      choose g hg using fun k : ℕ => (he f (x,decodeD k)).mp (a _)
      let w := fun i => g (decodeD (α := ℕ × ℕ) i).1 (decodeD (α := ℕ × ℕ) i).2
      refine ⟨w,fun m k _ n hn hf => ?_⟩
      simp only [plen] at hn
      dsimp only at hf ⊢
      rw [ptake _ hn.le,column_pref w hf]
      simpa only [w,pos,decodeD_encode] using hg k n
    · rintro ⟨w,hw⟩ b
      let k := Encodable.encode b
      refine (he f (x,b)).mpr ⟨fun i => w (pos k i),fun n => ?_⟩
      obtain ⟨d,hd⟩ := ((finite_lt_nat n).image (pos k)).bddAbove
      let m := n + d + k + 1
      have hn : n < m := by unfold m; omega
      have hf : Fits (pref w m) k n := by
        intro i hi
        have e : pos k i ≤ d := hd (mem_image_of_mem _ hi)
        rw [plen]
        unfold m
        omega
      have hh := hw m k (by simp; unfold m; omega) n (by simpa) hf
      dsimp only at hh
      rw [ptake _ hn.le,column_pref w hf,show decodeD k = b from decodeD_encode _] at hh
      exact hh

variable {p q : Baire → α → Prop}

theorem Cert.union (hp : Cert p) (hq : Cert q) : Cert fun f x => p f x ∨ q f x := by
  have hc : ComputablePred (fun z : α × ℕ => z.2 = 0) :=
    (Primrec.eq.comp snd (const 0)).computablePred
  have h := (Cert.gate hc (hp.comp fst)).inter (Cert.gate hc.not (hq.comp fst))
  apply (cert_ex (r := fun f x k => (k = 0 → p f x) ∧ (k ≠ 0 → q f x)) h).congr
  intro f x
  constructor
  · rintro ⟨k,a,b⟩
    exact (em (k = 0)).imp a b
  · rintro (a|b)
    · exact ⟨0,fun _ => a,fun e => (e rfl).elim⟩
    · exact ⟨1,by simp,fun _ => b⟩

theorem Both.congr (h : Both p) (e : ∀ f x, p f x ↔ q f x) : Both q :=
  ⟨h.1.congr e,h.2.congr fun f x => not_congr (e f x)⟩

theorem Both.comp (h : Both p) {g : β → α} (hg : Primrec g) : Both fun f x => p f (g x) :=
  ⟨h.1.comp hg,h.2.comp hg⟩

theorem Both.neg (h : Both p) : Both fun f x => ¬ p f x :=
  ⟨h.2,h.1.congr fun _ _ => not_not.symm⟩

theorem Both.inter (hp : Both p) (hq : Both q) : Both fun f x => p f x ∧ q f x :=
  ⟨hp.1.inter hq.1,(hp.2.union hq.2).congr fun _ _ => by tauto⟩

theorem Both.imp (hp : Both p) (hq : Both q) : Both fun f x => p f x → q f x :=
  (hp.inter hq.neg).neg.congr fun _ _ => by tauto

theorem Both.iff (hp : Both p) (hq : Both q) : Both fun f x => p f x ↔ q f x :=
  ((hp.imp hq).inter (hq.imp hp)).congr fun _ _ => iff_def.symm

theorem both_all [Inhabited β] {r : Baire → α → β → Prop}
    (h : Both fun f (z : α × β) => r f z.1 z.2) : Both fun f x => ∀ b, r f x b :=
  ⟨cert_all h.1,(cert_ex (r := fun f x b => ¬ r f x b) h.2).congr fun _ _ => not_forall.symm⟩

theorem both_ex [Inhabited β] {r : Baire → α → β → Prop}
    (h : Both fun f (z : α × β) => r f z.1 z.2) : Both fun f x => ∃ b, r f x b :=
  ⟨cert_ex h.1,(cert_all (r := fun f x b => ¬ r f x b) h.2).congr fun _ _ => not_exists.symm⟩

theorem cert_cp {r : α → Prop} (h : ComputablePred r) : Cert fun _ x => r x :=
  ⟨_,cp_comp h (fst (β := Word × Word)),fun _ _ =>
    ⟨fun hh => ⟨default,fun _ => hh⟩,fun ⟨_,hh⟩ => hh 0⟩⟩

theorem both_cp {r : α → Prop} (h : ComputablePred r) : Both fun _ x => r x :=
  ⟨cert_cp h,cert_cp h.not⟩

def bit (f : Baire) (i : RankIndex) := f (Encodable.encode i) = 0

theorem both_bit : Both bit := by
  have h : ∀ r : ℕ → Prop, ComputablePred r →
      Cert fun f (x : RankIndex) => r (f (Encodable.encode x)) := by
    intro r hr
    let test := fun z : RankIndex × Word × Word =>
      Encodable.encode z.1 < z.2.1.length → r (z.2.1.getD (Encodable.encode z.1) 0)
    refine ⟨test,cp_imp (nat_lt.comp (Primrec.encode.comp fst)
      (list_length.comp (fst.comp snd))).computablePred
      (cp_comp hr ((list_getD 0).comp (fst.comp snd) (Primrec.encode.comp fst))),?_⟩
    intro f x
    constructor
    · intro hh
      exact ⟨default,fun n hn => by
        simp only [plen] at hn
        simpa only [pref_getD f 0 hn] using hh⟩
    · rintro ⟨w,hw⟩
      have hh := hw (Encodable.encode x+1) (by simp)
      simpa only [pref_getD f 0 (Nat.lt_succ_self _)] using hh
  have eq := (Primrec.eq.comp (Primrec.id (α := ℕ)) (const 0)).computablePred
  exact ⟨h _ eq,h _ eq.not⟩

end InvariantsUniversality.TypicalConstantSelection
