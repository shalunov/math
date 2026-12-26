import Domain922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

abbrev T := S × S × S
def triple (x y z : X) (m : ℕ) : T := (pref x m,pref y m,pref z m)

theorem len (x : X) (m : ℕ) : (pref x m).length = m := by simp [pref]

theorem take (x : X) {m i : ℕ} (h : i ≤ m) : (pref x m).take i = pref x i := by
  simp only [pref, ← List.map_take, List.take_range, min_eq_left h]

theorem get (x : X) {m i : ℕ} (h : i < m) : (pref x m).getD i 0 = x i := by
  have hi : i < (pref x m).length := by rwa [len]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp [pref]

variable {α β : Type} [Primcodable α] [Primcodable β]
  {v w : α → Prop} {u : β → Prop} {f : α → β}

theorem pre (h : ComputablePred u) (g : Primrec f) :
    ComputablePred (fun a => u (f a)) := by
  obtain ⟨d,h⟩ := h
  exact ⟨fun a => d (f a), h.comp g.to_comp⟩

theorem conj (h : ComputablePred v) (g : ComputablePred w) :
    ComputablePred (fun a => v a ∧ w a) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact Computable.computablePred ((Primrec.and.to_comp.comp h g).of_eq (by simp))

theorem disj (h : ComputablePred v) (g : ComputablePred w) :
    ComputablePred (fun a => v a ∨ w a) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact Computable.computablePred ((Primrec.or.to_comp.comp h g).of_eq (by simp))

def left (i : ℕ) := i.unpair.1
def right (i : ℕ) := i.unpair.2

theorem pl : Primrec left := Primrec.fst.comp Primrec.unpair
theorem pr : Primrec right := Primrec.snd.comp Primrec.unpair

def sub (f : ℕ → ℕ) (a : T) : T :=
  let n := f a.1.length
  (a.1.take n, a.2.1.take n, (a.2.2.map f).take n)

theorem sub_pr {g : ℕ → ℕ} (h : Primrec g) : Primrec (sub g) := by
  have n : Primrec (fun a : T => g a.1.length) := h.comp (Primrec.list_length.comp Primrec.fst)
  exact (Primrec.list_take.comp n Primrec.fst).pair
    ((Primrec.list_take.comp n (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.list_take.comp n (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec₂.mk (h.comp Primrec.snd)))))

theorem sub_eq (x y z : X) (m : ℕ) {g : ℕ → ℕ} (h : g m ≤ m) :
    sub g (triple x y z m) = triple x y (g ∘ z) (g m) := by
  have e : (pref z m).map g = pref (g ∘ z) m := by simp [pref]
  simp only [sub,triple,len,take _ h,e]

theorem sub_all (x y z : X) (t s : T → Prop) (op : Prop → Prop → Prop) :
    (∀ m, op (t (sub left (triple x y z m))) (s (sub right (triple x y z m)))) ↔
    ∀ i j, op (t (triple x y (left ∘ z) i)) (s (triple x y (right ∘ z) j)) := by
  have hl (m : ℕ) : left m ≤ m := unpair_left_le m
  have hr (m : ℕ) : right m ≤ m := unpair_right_le m
  simp only [sub_eq x y z _ (hl _),sub_eq x y z _ (hr _)]
  exact ⟨fun h i j => by simpa [left,right] using h (pair i j), fun h m => h _ _⟩

variable {P R : X → X → Prop}

theorem an_both (h : an P) (g : an R) (op : Prop → Prop → Prop)
    (ho : ∀ {a b : T → Prop}, ComputablePred a → ComputablePred b →
      ComputablePred (fun i => op (a i) (b i)))
    (hw : ∀ A B : X → ℕ → Prop,
      op (∃ a, ∀ i, A a i) (∃ b, ∀ j, B b j) ↔
      ∃ a b, ∀ i j, op (A a i) (B b j)) :
    an (fun x y => op (P x y) (R x y)) := by
  obtain ⟨t,ht,et⟩ := h
  obtain ⟨s,hs,es⟩ := g
  refine ⟨_,ho (pre ht (sub_pr pl)) (pre hs (sub_pr pr)),fun x y => ?_⟩
  simp only [et,es]
  refine (hw (fun a i => t (triple x y a i)) (fun b j => s (triple x y b j))).trans ?_
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨fun i => pair (a i) (b i), (sub_all _ _ _ t s op).mpr ?_⟩
    simpa [left,right,Function.comp_def] using h
  · rintro ⟨z,h⟩
    exact ⟨_,_,(sub_all _ _ z t s op).mp h⟩

theorem an_and (h : an P) (g : an R) : an (fun x y => P x y ∧ R x y) := by
  apply an_both h g And conj
  intro A B
  exact ⟨fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ => ⟨a,b,fun i j => ⟨ha i,hb j⟩⟩,
    fun ⟨a,b,h⟩ => ⟨⟨a,fun i => (h i 0).1⟩,⟨b,fun j => (h 0 j).2⟩⟩⟩

theorem an_or (h : an P) (g : an R) : an (fun x y => P x y ∨ R x y) := by
  apply an_both h g Or disj
  intro A B
  constructor
  · rintro (⟨a,h⟩ | ⟨b,h⟩)
    · exact ⟨a,a,fun i _ => .inl (h i)⟩
    exact ⟨b,b,fun _ j => .inr (h j)⟩
  rintro ⟨a,b,h⟩
  by_cases e : ∀ i, A a i
  · exact .inl ⟨a,e⟩
  obtain ⟨i,hi⟩ := not_forall.mp e
  exact .inr ⟨b,fun j => (h i j).resolve_left hi⟩

theorem an_eqv (h : an P) (e : ∀ x y, P x y ↔ R x y) : an R := by
  obtain ⟨t,c,h⟩ := h
  exact ⟨t,c,fun x y => (e x y).symm.trans (h x y)⟩

theorem d_not (h : delta P) : delta (fun x y => ¬ P x y) :=
  ⟨h.2,an_eqv h.1 (fun _ _ => not_not.symm)⟩

theorem d_and (h : delta P) (g : delta R) : delta (fun x y => P x y ∧ R x y) :=
  ⟨an_and h.1 g.1,an_eqv (an_or h.2 g.2) (fun _ _ => not_and_or.symm)⟩

theorem d_or (h : delta P) (g : delta R) : delta (fun x y => P x y ∨ R x y) :=
  ⟨an_or h.1 g.1,an_eqv (an_and h.2 g.2) (fun _ _ => not_or.symm)⟩

theorem d_closed {t : T → Prop} (ht : ComputablePred t)
    (h : ∀ x y z, P x y ↔ ∀ m, t (triple x y z m))
    (indep : ∀ x y z z' m, t (triple x y z m) ↔ t (triple x y z' m)) :
    delta P := by
  refine ⟨⟨t,ht,fun x y => ⟨fun e => ⟨x,(h x y x).mp e⟩,
    fun ⟨z,e⟩ => (h x y z).mpr e⟩⟩,?_⟩
  let i (a : T) := a.2.2.getD 0 0
  have hi : Primrec i := (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
  have cp := disj (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst) hi).computablePred
    (pre ht.not ((Primrec.list_take.comp hi Primrec.fst).pair
      ((Primrec.list_take.comp hi (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.list_take.comp hi (Primrec.snd.comp Primrec.snd)))))
  refine ⟨_,cp,fun x y => ?_⟩
  have e (z : X) (m : ℕ) (hm : 0 < m) : i (triple x y z m) = z 0 := get z hm
  constructor
  · intro f
    obtain ⟨n,hn⟩ := not_forall.mp (mt (h x y x).mpr f)
    let z : X := fun _ => n
    refine ⟨z, fun m => ?_⟩
    simp only [len]
    by_cases hm : m = 0
    · exact .inl (hm ▸ Nat.zero_le _)
    have ei : i (triple x y z m) = n := e z m (Nat.pos_of_ne_zero hm)
    simp only [triple] at ei
    rw [ei]
    rcases le_or_gt m n with l | l
    · exact .inl l
    right
    simp only [take _ l.le]
    exact mt (indep x y z x n).mp hn
  · rintro ⟨z,hz⟩ hp
    specialize hz (z 0 + 1)
    have ei := e z _ (Nat.succ_pos (z 0))
    simp only [triple] at ei
    simp only [ei,len,Nat.not_succ_le_self,false_or,take _ (Nat.le_succ _)] at hz
    exact hz ((h x y z).mp hp _)


theorem d_rc {B : Set X} (h : rc B) : delta (fun x _ => x ∈ B) := by
  obtain ⟨_,ht,h⟩ := h
  exact d_closed (pre ht Primrec.fst) (fun x _ _ => h x) (fun _ _ _ _ _ => Iff.rfl)

theorem d_rc' {B : Set X} (h : rc B) : delta (fun _ y => y ∈ B) := by
  obtain ⟨_,ht,h⟩ := h
  exact d_closed (pre ht (Primrec.fst.comp Primrec.snd)) (fun _ y _ => h y)
    (fun _ _ _ _ _ => Iff.rfl)

theorem d_eq : delta (fun x y => x = y) := by
  refine d_closed (Primrec.eq.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)).computablePred ?_ (fun _ _ _ _ _ => Iff.rfl)
  intro x y _
  constructor
  · rintro rfl _
    rfl
  intro h
  funext i
  exact (get x (Nat.lt_succ_self i)).symm.trans
    ((congrArg (fun a : S => a.getD i 0) (h (i+1))).trans (get y (Nat.lt_succ_self i)))

def mix (x y z : X) : X := fun i => pair (pair (x i) (y i)) (z i)

def merge (a : T) := (List.range a.1.length).map fun i =>
  pair (pair (a.1.getD i 0) (a.2.1.getD i 0)) (a.2.2.getD i 0)

theorem merge_pr : Primrec merge := by
  have g {f : T → S} (h : Primrec f) : Primrec (fun a : T × ℕ => (f a.1).getD a.2 0) :=
    (Primrec.list_getD 0).comp (h.comp Primrec.fst) Primrec.snd
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec₂.mk (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (g Primrec.fst) (g (Primrec.fst.comp Primrec.snd)))
      (g (Primrec.snd.comp Primrec.snd))))

theorem by_test {p : ℕ → X → Prop} (t : Test p)
    (e : ∀ x y, P x y ↔ ∃ z, ∀ i, p i (mix x y z)) : an P := by
  refine ⟨_,(Primrec.eq.comp (t.pr.comp merge_pr) (Primrec.const true)).computablePred,
    fun x y => (e x y).trans (exists_congr fun z => (t.correct _).trans ?_)⟩
  apply forall_congr'
  intro m
  have a : merge (triple x y z m) = pref (mix x y z) m := by
    simp only [merge,triple,len]
    apply List.map_congr_left
    intro i hi
    have l := List.mem_range.mp hi
    simp only [get _ l,mix]
  unfold triple at a
  rw [a]
  rfl

def fstIn (u : X) : X := fun i => (u i).unpair.1.unpair.1
def sndIn (u : X) : X := fun i => (u i).unpair.1.unpair.2
def wit (u : X) : X := fun i => (u i).unpair.2

theorem fst_mix (x y z : X) : fstIn (mix x y z) = x := by funext i; simp [fstIn,mix]
theorem snd_mix (x y z : X) : sndIn (mix x y z) = y := by funext i; simp [sndIn,mix]
theorem wit_mix (x y z : X) : wit (mix x y z) = z := by funext i; simp [wit,mix]

def testBits {i j : InvariantsUniversality.Effective.KW922Eval.N}
    (a : Read i) (b : Read j) : Test (fun k u =>
    proj (fstIn u) (i k u) (j k u) = proj (sndIn u) (i k u) (j k u)) :=
  Test.eq ((a.p b).lookup.l.l.l.map₂ (Read.const 1) Primrec.beq)
    ((a.p b).lookup.l.r.l.map₂ (Read.const 1) Primrec.beq)

def agree (i : ℕ) (u : X) : Prop :=
  wit u 0 ≤ i.unpair.1 → wit u (i.unpair.1+1) ≤ i.unpair.2 →
  proj (fstIn u) i.unpair.1 i.unpair.2 = proj (sndIn u) i.unpair.1 i.unpair.2

def agree_test : Test agree :=
  (Test.le (Read.const 0).lookup.r Read.var.l).imp
    ((Test.le (Read.var.l.map Primrec.succ).lookup.r Read.var.r).imp
      (testBits Read.var.l Read.var.r))

def differ (i : ℕ) (u : X) : Prop :=
  let r := wit u (pair 0 i.unpair.1)
  let k := wit u (pair 1 i)
  i.unpair.1 ≤ r ∧ i.unpair.2 ≤ k ∧ proj (fstIn u) r k ≠ proj (sndIn u) r k

def differ_test : Test differ :=
  let a := ((Read.const 0).p Read.var.l).lookup.r
  let b := ((Read.const 1).p Read.var).lookup.r
  (Test.le Read.var.l a).and ((Test.le Read.var.r b).and (testBits a b).not)

theorem d_F : delta (fun x y => F (proj x) (proj y)) := by
  constructor
  · apply by_test agree_test
    intro x y
    simp only [agree,wit_mix,fst_mix,snd_mix]
    constructor
    · rintro ⟨R,h⟩
      have e (r : ℕ) : ∃ K, R ≤ r → ∀ k ≥ K, proj x r k = proj y r k := by
        by_cases hr : R ≤ r
        · obtain ⟨K,hK⟩ := h r hr
          exact ⟨K,fun _ => hK⟩
        exact ⟨0,fun a => (hr a).elim⟩
      choose K hK using e
      exact ⟨fun n => Nat.casesOn n R K,fun i h₁ h₂ => hK _ h₁ _ h₂⟩
    · rintro ⟨z,h⟩
      exact ⟨z 0,fun r hr => ⟨z (r+1),fun k hk => by
        have g := h (pair r k)
        rw [unpair_pair] at g
        exact g hr hk⟩⟩
  · apply by_test differ_test
    intro x y
    simp only [differ,wit_mix,fst_mix,snd_mix,F]
    push Not
    constructor
    · intro h
      choose r hr g using h
      choose k hk f using g
      let z : X := fun i => if i.unpair.1 = 0 then r i.unpair.2
        else k i.unpair.2.unpair.1 i.unpair.2.unpair.2
      exact ⟨z,fun i => by simp [z,hr,hk,f]⟩
    · rintro ⟨z,h⟩ R
      refine ⟨z (pair 0 R),by simpa using (h (pair R 0)).1, fun K => ?_⟩
      exact ⟨z (pair 1 (pair R K)),by simpa using (h (pair R K)).2⟩

theorem effective {B : Set X} (h : rc B) : delta (E B).r :=
  d_or d_eq (d_and (d_rc h) (d_and (d_rc' h) d_F))

open Classical in
noncomputable def paste (B : Set X) (a : X) (s : X → X) (x : X) :=
  if x ∈ B then a else s x

theorem paste_delta {B : Set X} (h : rc B) {a : X} {s : X → X}
    (ha : delta (fun _ y => a = y)) (hs : delta (fun x y => s x = y)) :
    delta (fun x y => paste B a s x = y) := by
  have e : (fun x y => paste B a s x = y) =
      (fun x y => (x ∈ B ∧ a = y) ∨ (¬x ∈ B ∧ s x = y)) := by
    funext x y
    by_cases hx : x ∈ B <;> simp [paste,hx]
  rw [e]
  exact d_or (d_and (d_rc h) ha) (d_and (d_not (d_rc h)) hs)

theorem paste_spec {B : Set X} {a : X} {s : X → X}
    (ha : ∀ x ∈ B, P x a) (hs : ∀ x, P x (s x)) :
    (∀ x, P x (paste B a s x)) ∧
    (∀ x y, (E B).r x y → paste B a s x = paste B a s y) ∧
    ∀ x ∈ B, paste B a s x = a := by
  refine ⟨fun x => ?_, ?_, fun x hx => by simp [paste,hx]⟩
  · by_cases hx : x ∈ B
    · simpa [paste,hx] using ha x hx
    simpa [paste,hx] using hs x
  rintro x y (rfl | ⟨hx,hy,_⟩)
  · rfl
  simp [paste,hx,hy]

end IU922
