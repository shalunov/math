import IU921LeastPath
open Primrec
namespace InvariantsUniversality.TypicalConstantSelection

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- A single auxiliary real, with its finite prefixes checked uniformly in
the finite prefixes of the oracle. -/
def Cert (p : Baire → α → Prop) : Prop :=
  ∃ T : α × Word × Word → Prop, ComputablePred T ∧
    ∀ f x, p f x ↔ ∃ w : Baire, ∀ n, T (x,pref f n,pref w n)

def Both (p : Baire → α → Prop) : Prop := Cert p ∧ Cert (fun f x => ¬p f x)

variable {p q : Baire → α → Prop}

theorem Cert.congr (h : Cert p) (e : ∀ f x, p f x ↔ q f x) : Cert q := by
  obtain ⟨T,ht,he⟩ := h
  exact ⟨T,ht,fun f x => (e f x).symm.trans (he f x)⟩

theorem Cert.comp (h : Cert p) {g : β → α} (hg : Primrec g) :
    Cert (fun f x => p f (g x)) := by
  obtain ⟨T,ht,he⟩ := h
  exact ⟨_,cp_comp ht ((hg.comp fst).pair snd),fun f x => he f (g x)⟩

theorem Cert.gate {r : α → Prop} (hr : ComputablePred r) (h : Cert p) :
    Cert (fun f x => r x → p f x) := by
  obtain ⟨T,ht,he⟩ := h
  refine ⟨_,cp_imp (cp_comp hr fst) ht,fun f x => ?_⟩
  simp only [he]
  by_cases hx : r x
  · simp [hx]
  · exact ⟨fun _ => ⟨default,fun _ a => (hx a).elim⟩,fun _ a => (hx a).elim⟩

def part (g : ℕ × ℕ → ℕ) (t : Word) : Word := t.map fun k => g (decodeD k)
def pack (a b : Baire) : Baire := fun i => Encodable.encode (a i,b i)

theorem pr_part {g : ℕ × ℕ → ℕ} (hg : Primrec g) : Primrec (part g) :=
  list_map Primrec.id ((hg.comp pr_decodeD).comp snd).to₂

theorem part_pref (g : ℕ × ℕ → ℕ) (w : Baire) (n : ℕ) :
    part g (pref w n) = pref (fun i => g (decodeD (w i))) n := by
  simp [part,pref,Function.comp_def]

theorem part_pack (g : ℕ × ℕ → ℕ) (a b : Baire) (n : ℕ) :
    part g (pref (pack a b) n) = pref (fun i => g (a i,b i)) n := by
  simp only [part_pref,pack,decodeD_encode]

theorem Cert.inter (hp : Cert p) (hq : Cert q) : Cert fun f x => p f x ∧ q f x := by
  obtain ⟨T,ht,he⟩ := hp
  obtain ⟨U,hu,hu'⟩ := hq
  let test := fun z : α × Word × Word =>
    T (z.1,z.2.1,part Prod.fst z.2.2) ∧ U (z.1,z.2.1,part Prod.snd z.2.2)
  refine ⟨test,?_,fun f x => ?_⟩
  · exact cp_and
      (cp_comp ht (fst.pair ((fst.comp snd).pair ((pr_part fst).comp (snd.comp snd)))))
      (cp_comp hu (fst.pair ((fst.comp snd).pair ((pr_part snd).comp (snd.comp snd)))))
  · simp only [he,hu']
    constructor
    · rintro ⟨⟨w,hw⟩,⟨z,hz⟩⟩
      exact ⟨pack w z,fun n => by simp only [test,part_pack]; exact ⟨hw n,hz n⟩⟩
    · rintro ⟨w,hw⟩
      simp only [test,part_pref] at hw
      exact ⟨⟨_,fun n => (hw n).1⟩,⟨_,fun n => (hw n).2⟩⟩

theorem Cert.exists_real (hp : Cert p) : Projection (fun x _ => x) {x | ∃ f, p f x} := by
  obtain ⟨T,ht,he⟩ := hp
  refine ⟨fun z => T (z.1,part Prod.fst z.2,part Prod.snd z.2),
    cp_comp ht (fst.pair (((pr_part fst).comp snd).pair ((pr_part snd).comp snd))),
    fun x => ?_⟩
  simp only [Set.mem_ofPred_eq,he]
  constructor
  · rintro ⟨a,b,hab⟩
    exact ⟨pack a b,fun n => by rw [part_pack,part_pack]; exact hab n⟩
  · rintro ⟨w,hw⟩
    simp only [part_pref] at hw
    exact ⟨_,_,hw⟩

theorem cert_ex [Inhabited β] {r : Baire → α → β → Prop}
    (h : Cert fun f (z : α × β) => r f z.1 z.2) : Cert fun f x => ∃ b, r f x b := by
  obtain ⟨T,ht,he⟩ := h
  let test := fun z : α × Word × Word => ∀ n < z.2.2.length,
    T ((z.1,decodeD (decodeD (α := ℕ × ℕ) (z.2.2.getD 0 0)).1), z.2.1.take n,(part Prod.snd z.2.2).take n)
  refine ⟨test,?_,fun f x => ?_⟩
  · apply cp_ball (list_length.comp (snd.comp snd))
    have w : Primrec (fun z : (α × Word × Word) × ℕ => z.1.2.2) := snd.comp (snd.comp fst)
    exact cp_comp ht (((fst.comp fst).pair
      (pr_decodeD.comp (fst.comp ((pr_decodeD (α := ℕ × ℕ)).comp ((list_getD 0).comp w (const 0)))))).pair
      ((list_take.comp snd (fst.comp (snd.comp fst))).pair
      (list_take.comp snd ((pr_part snd).comp w))))
  · constructor
    · rintro ⟨b,hb⟩
      obtain ⟨w,hw⟩ := (he f (x,b)).mp hb
      let z := pack (fun _ => Encodable.encode b) w
      refine ⟨z,fun m n hn => ?_⟩
      simp only [plen] at hn
      dsimp only
      have hh : decodeD (α := β) (decodeD (α := ℕ × ℕ) ((pref z m).getD 0 0)).1 = b := by
        rw [pref_getD _ _ (show 0 < m by omega)]
        simp only [z,pack,decodeD_encode]
      rw [hh,ptake _ hn.le]
      simp only [z,part_pack,ptake _ hn.le]
      exact hw n
    · rintro ⟨w,hw⟩
      refine ⟨decodeD (decodeD (α := ℕ × ℕ) (w 0)).1,(he f (x,decodeD (decodeD (α := ℕ × ℕ) (w 0)).1)).mpr
        ⟨fun i => (decodeD (α := ℕ × ℕ) (w i)).2,fun n => ?_⟩⟩
      have hh := hw (n+1) n (by simp)
      simpa only [pref_getD w 0 (show 0 < n+1 by omega),part_pref,ptake _ (Nat.le_succ n)] using hh

end InvariantsUniversality.TypicalConstantSelection
