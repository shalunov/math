import IUFixedPool
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite dyadic strings with their actual numerical codes

A history of length n stores the two list codes for a word and for that
word with a fixed final bit. The initial codes are those of the empty
word and the singleton. A step prepends the same bit to both words.
Both endpoint tables use the pairing and successor operations of the
arithmetic fragment. No coding or decoding predicate is a model primitive.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet Pool
open Encodable (encode)

namespace PrefixSchema

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

def consF (w T b x y : Tm) : Fm :=
  Eb w fun u => cell T b x u ∧ₘ succF u y

def stepF (w T zero one u v x y : Tm) : Fm :=
  (consF w T zero u x ∧ₘ consF w T zero v y) ∨ₘ
  (consF w T one u x ∧ₘ consF w T one v y)

def historyF (w T zero one seed n x y : Tm) : Fm :=
  E fun g => pack n (pack x y) ∊ₘ g ∧ₘ
    Ab w fun m => Ab w fun a => Ab w fun d => pack m (pack a d) ∊ₘ g ⟹ₘ
      (m ≐ₘ zero ∧ₘ a ≐ₘ zero ∧ₘ d ≐ₘ seed) ∨ₘ
      Eb w fun j => Eb w fun u => Eb w fun v =>
        succF j m ∧ₘ pack j (pack u v) ∊ₘ g ∧ₘ stepF w T zero one u v a d

def edgeSep (last : Bool) : Formula :=
  (A fun w => A fun T => A fun zero => A fun one => A fun seed => A fun b =>
    A fun S => separate S fun e =>
      Eb w fun i => Eb w fun k => e ≐ₘ pack i k ∧ₘ
      Eb w fun n => Eb w fun x => Eb w fun y => Eb w fun m => Eb w fun z =>
        cell T n x i ∧ₘ historyF w T zero one seed n x y ∧ₘ
        succF n m ∧ₘ (if last then z ≐ₘ y else consF w T b x z) ∧ₘ cell T m z k) 0

def bitSep : Formula :=
  (A fun w => A fun zero => A fun Z => A fun O => A fun S => separate S fun e =>
    Eb w fun x => Eb w fun i => e ≐ₘ pack x i ∧ₘ
      E fun g => pack x i ∊ₘ g ∧ₘ
        Ab w fun y => Ab w fun j => pack y j ∊ₘ g ⟹ₘ
          (j ≐ₘ zero ∧ₘ Eb w fun t => pack t y ∊ₘ O) ∨ₘ
          Eb w fun k => Eb w fun t =>
            succF k j ∧ₘ (pack t y ∊ₘ Z ∨ₘ pack t y ∊ₘ O) ∧ₘ pack t k ∊ₘ g) 0

end PrefixSchema

open PrefixSchema

def prefixSentences : List Formula := [edgeSep false,edgeSep true,bitSep]

theorem prefixClosed (s : Formula) (hs : s ∈ prefixSentences) : s.Scoped 0 := by
  simp only [prefixSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl <;> decide

namespace PrefixSchema

private def Pairing (T : ZFSet.{0}) : Prop :=
  ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ T ↔ Nat.pair i j = k

private def Cons (T b x y : ZFSet.{0}) : Prop :=
  ∃ u ∈ ZFSet.omega, pair (pair b x) u ∈ T ∧ Succ u y

private def Step (T u v x y : ZFSet.{0}) : Prop :=
  (Cons T (nat 0) u x ∧ Cons T (nat 0) v y) ∨
  (Cons T (nat 1) u x ∧ Cons T (nat 1) v y)

private def History (M T seed n x y : ZFSet.{0}) : Prop :=
  ∃ g ∈ M, pair n (pair x y) ∈ g ∧
    ∀ m ∈ ZFSet.omega, ∀ a ∈ ZFSet.omega, ∀ d ∈ ZFSet.omega, pair m (pair a d) ∈ g →
      (m = nat 0 ∧ a = nat 0 ∧ d = seed) ∨
      ∃ j ∈ ZFSet.omega, ∃ u ∈ ZFSet.omega, ∃ v ∈ ZFSet.omega,
        Succ j m ∧ pair j (pair u v) ∈ g ∧ Step T u v a d

private def Edge (last : Bool) (M T seed b i k : ZFSet.{0}) : Prop :=
  ∃ n ∈ ZFSet.omega, ∃ x ∈ ZFSet.omega, ∃ y ∈ ZFSet.omega,
    ∃ m ∈ ZFSet.omega, ∃ z ∈ ZFSet.omega,
      pair (pair n x) i ∈ T ∧ History M T seed n x y ∧ Succ n m ∧
      (if last then z = y else Cons T b x z) ∧ pair (pair m z) k ∈ T

private def word (l : List Bool) : ℕ := Nat.pair l.length (encode l)

private def output (last bit : Bool) (l : List Bool) : List Bool :=
  if last then l ++ [bit] else bit :: l

private theorem word_inj : Function.Injective word :=
  fun _ _ eq => Encodable.encode_injective (Nat.pair_eq_pair.mp eq).2

private theorem word_ofFn {n} (s : Fin n → Bool) : word (List.ofFn s) = Dyadic.number s := by
  rw [word,List.length_ofFn,Dyadic.number]

private theorem word_get (l : List Bool) : Dyadic.number l.get = word l := by
  rw [← word_ofFn,List.ofFn_get]

variable {M T : ZFSet.{0}} (B : GroundBase M) (hn : ∀ n, nat n ∈ M) (ht : Pairing T)

include ht in
private theorem cons_iff (b : Bool) (l : List Bool) (y : ℕ) :
    Cons T (nat (encode b)) (nat (encode l)) (nat y) ↔ encode (b :: l) = y := by
  rw [Encodable.encode_list_cons]
  constructor
  · rintro ⟨u,hu,he,hs⟩
    obtain ⟨j,rfl⟩ := omega_cases hu
    obtain rfl := (ht _ _ _).mp he
    exact (succ_iff _ _).mp hs
  · rintro rfl
    exact ⟨_,nat_omega _,(ht _ _ _).mpr rfl,(succ_iff _ _).mpr rfl⟩

include ht in
private theorem step_iff (l r : List Bool) (x y : ℕ) :
    Step T (nat (encode l)) (nat (encode r)) (nat x) (nat y) ↔
      ∃ b : Bool, encode (b :: l) = x ∧ encode (b :: r) = y := by
  constructor
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact ⟨false,(cons_iff ht false l x).mp hx,(cons_iff ht false r y).mp hy⟩
    · exact ⟨true,(cons_iff ht true l x).mp hx,(cons_iff ht true r y).mp hy⟩
  · rintro ⟨b,hx,hy⟩
    have e := And.intro ((cons_iff ht b l x).mpr hx) ((cons_iff ht b r y).mpr hy)
    cases b
    · exact .inl e
    · exact .inr e

include B hn ht in
private theorem history_iff (bit : Bool) (n x y : ℕ) :
    History M T (nat (encode [bit])) (nat n) (nat x) (nat y) ↔
      ∃ l : List Bool, l.length = n ∧ encode l = x ∧ encode (l ++ [bit]) = y := by
  induction n generalizing x y with
  | zero =>
    constructor
    · rintro ⟨g,_,h,hs⟩
      rcases hs _ (nat_omega 0) _ (nat_omega x) _ (nat_omega y) h with
        ⟨_,hx,hy⟩ | ⟨j,hj,_,_,_,_,he,_⟩
      · exact ⟨[],rfl,nat_injective hx.symm,nat_injective hy.symm⟩
      · obtain ⟨m,rfl⟩ := omega_cases hj
        exact (Nat.succ_ne_zero m ((succ_iff _ _).mp he)).elim
    · rintro ⟨l,hl,rfl,rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp hl
      refine ⟨_,B.singleton (B.pair (hn 0) (B.pair (hn _) (hn _))),mem_singleton.mpr rfl,?_⟩
      intro m _ a _ d _ h
      obtain ⟨rfl,e⟩ := pair_inj.mp (mem_singleton.mp h)
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact .inl ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    constructor
    · rintro ⟨g,hg,h,hs⟩
      rcases hs _ (nat_omega (n+1)) _ (nat_omega x) _ (nat_omega y) h with
        ⟨h0,_⟩ | ⟨j,hj,u,hu,v,hv,he,hg',hstep⟩
      · exact (Nat.succ_ne_zero n (nat_injective h0)).elim
      obtain ⟨m,rfl⟩ := omega_cases hj
      obtain rfl := Nat.succ.inj ((succ_iff _ _).mp he)
      obtain ⟨p,rfl⟩ := omega_cases hu
      obtain ⟨q,rfl⟩ := omega_cases hv
      obtain ⟨l,hl,rfl,rfl⟩ := (ih p q).mp ⟨g,hg,hg',hs⟩
      obtain ⟨b,hx,hy⟩ := (step_iff ht l (l ++ [bit]) x y).mp hstep
      exact ⟨b :: l,congrArg Nat.succ hl,hx,hy⟩
    · rintro ⟨l,hl,rfl,rfl⟩
      cases l with
      | nil => cases hl
      | cons b l =>
        have hl' : l.length = n := Nat.succ.inj hl
        obtain ⟨g,hg,h,hs⟩ := (ih (encode l) (encode (l ++ [bit]))).mpr ⟨l,hl',rfl,rfl⟩
        refine ⟨_,insert_mem B (B.pair (hn (n+1)) (B.pair (hn _) (hn _))) hg,mem_insert _ _,?_⟩
        intro m hm a ha d hd hmem
        rcases mem_insert_iff.mp hmem with hr | old
        · obtain ⟨rfl,e⟩ := pair_inj.mp hr
          obtain ⟨rfl,rfl⟩ := pair_inj.mp e
          exact .inr ⟨_,nat_omega n,_,nat_omega (encode l),_,nat_omega (encode (l ++ [bit])),
            (succ_iff _ _).mpr rfl,mem_insert_of_mem _ h,
            (step_iff ht l (l ++ [bit]) _ _).mpr ⟨b,rfl,rfl⟩⟩
        · rcases hs m hm a ha d hd old with base | ⟨j,hj,u,hu,v,hv,he,hg',step⟩
          · exact .inl base
          · exact .inr ⟨j,hj,u,hu,v,hv,he,mem_insert_of_mem _ hg',step⟩

include ht in
private theorem out_iff (last bit : Bool) (l : List Bool) (z : ℕ) :
    (if last then nat z = nat (encode (l ++ [bit]))
      else Cons T (nat (encode bit)) (nat (encode l)) (nat z)) ↔
      encode (output last bit l) = z := by
  cases last
  · exact cons_iff ht bit l z
  · exact nat_injective.eq_iff.trans eq_comm

private theorem out_length (last bit : Bool) (l : List Bool) :
    (output last bit l).length = l.length + 1 := by
  cases last <;> simp [output]

include B hn ht in
private theorem edge_iff (last bit : Bool) (i k : ℕ) :
    Edge last M T (nat (encode [bit])) (nat (encode bit)) (nat i) (nat k) ↔
      ∃ l : List Bool, word l = i ∧ word (output last bit l) = k := by
  constructor
  · rintro ⟨n,hn',x,hx,y,hy,m,hm,z,hz,hi,hist,hs,ho,hk⟩
    obtain ⟨r,rfl⟩ := omega_cases hn'
    obtain ⟨p,rfl⟩ := omega_cases hx
    obtain ⟨q,rfl⟩ := omega_cases hy
    obtain ⟨s,rfl⟩ := omega_cases hm
    obtain ⟨t,rfl⟩ := omega_cases hz
    obtain ⟨l,rfl,rfl,rfl⟩ := (history_iff B hn ht bit r p q).mp hist
    obtain rfl := (succ_iff _ _).mp hs
    obtain rfl := (out_iff ht last bit l t).mp ho
    refine ⟨l,(ht _ _ _).mp hi,?_⟩
    rw [word,out_length]
    exact (ht _ _ _).mp hk
  · rintro ⟨l,rfl,rfl⟩
    refine ⟨_,nat_omega l.length,_,nat_omega (encode l),_,nat_omega (encode (l ++ [bit])),
      _,nat_omega (l.length + 1),_,nat_omega (encode (output last bit l)),
      (ht _ _ _).mpr rfl,(history_iff B hn ht bit _ _ _).mpr ⟨l,rfl,rfl,rfl⟩,
      (succ_iff _ _).mpr rfl,(out_iff ht last bit l _).mpr rfl,(ht _ _ _).mpr ?_⟩
    rw [word,out_length]

private def Graph (last bit : Bool) (F : ZFSet.{0}) : Prop :=
  ∀ e, e ∈ F ↔ ∃ l : List Bool, e = pair (nat (word l)) (nat (word (output last bit l)))

private theorem at_word {last bit : Bool} {F : ZFSet.{0}} (g : Graph last bit F)
    {n : ℕ} (s : Fin n → Bool) (k : ℕ) :
    pair (nat (Dyadic.number s)) (nat k) ∈ F ↔ word (output last bit (List.ofFn s)) = k := by
  rw [g,← word_ofFn]
  constructor
  · rintro ⟨l,eq⟩
    obtain ⟨h₁,h₂⟩ := pair_inj.mp eq
    obtain rfl := word_inj (nat_injective h₁)
    exact nat_injective h₂.symm
  · rintro rfl
    exact ⟨_,rfl⟩

private theorem domain {last bit : Bool} {F : ZFSet.{0}} (P : InternalForcing M)
    (C : CheckFragment M) (hw : ZFSet.omega ∈ M) (hF : F ∈ M) (g : Graph last bit F) :
    ∃ S ∈ M, ∀ k : ℕ, nat k ∈ S ↔
      ∃ (n : ℕ) (s : Fin n → Bool), Dyadic.number s = k := by
  have hnat (n : ℕ) := P.down hw (nat_omega n)
  obtain ⟨S,hS,spec⟩ := C.domain F hF (by
    intro e he
    obtain ⟨l,rfl⟩ := (g e).mp he
    exact ⟨_,hnat _,⟨_,hnat _,rfl⟩,fun _ _ ⟨_,_,eq⟩ => (pair_inj.mp eq).1.symm⟩)
  refine ⟨S,hS,fun k => ?_⟩
  rw [spec _ (hnat k)]
  constructor
  · rintro ⟨e,he,v,_,rfl⟩
    obtain ⟨l,eq⟩ := (g _).mp he
    exact ⟨l.length,l.get,(word_get l).trans (nat_injective (pair_inj.mp eq).1.symm)⟩
  · rintro ⟨n,s,rfl⟩
    exact ⟨_,(at_word g s _).mpr rfl,_,hnat _,rfl⟩

variable (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ prefixSentences, s.Realize M []) (hp : ∀ s ∈ poolSentences, s.Realize M [])
    (hw : ZFSet.omega ∈ M)

include P hM h hp hw in
private theorem build (last bit : Bool) : ∃ F ∈ M, Graph last bit F := by
  have hnat (n : ℕ) := P.down hw (nat_omega n)
  obtain ⟨t,hT,et⟩ := pairTable P hM hp hw
  have hpair : Pairing t := et
  have base := groundBase P (hM.base P)
  have H := base.prod hw hw
  have hs : edgeSep last ∈ prefixSentences := by cases last <;> simp [prefixSentences]
  have eval := (realize_iff P (hM.base P) _ (prefixClosed _ hs)).mp (h _ hs)
  have sep : DecisionFormula.Separate M (prod ZFSet.omega ZFSet.omega) (fun e =>
      ∃ i ∈ ZFSet.omega, ∃ k ∈ ZFSet.omega, e = pair i k ∧
        Edge last M t (nat (encode [bit])) (nat (encode bit)) i k) := by
    cases last <;> exact eval _ hw _ hT _ (hnat 0) _ (hnat 1) _ (hnat (encode [bit]))
      _ (hnat (encode bit)) _ H
  obtain ⟨F,hF,spec⟩ := sep
  refine ⟨F,hF,fun e => ?_⟩
  constructor
  · intro he
    obtain ⟨_,i,hi,k,hk,rfl,R⟩ := (spec e (P.down hF he)).mp he
    obtain ⟨a,rfl⟩ := omega_cases hi
    obtain ⟨b,rfl⟩ := omega_cases hk
    obtain ⟨l,rfl,rfl⟩ := (edge_iff base hnat hpair last bit a b).mp R
    exact ⟨l,rfl⟩
  · rintro ⟨l,rfl⟩
    have he := pair_mem_prod.mpr ⟨nat_omega (word l),nat_omega (word (output last bit l))⟩
    exact (spec _ (P.down H he)).mpr ⟨he,_,nat_omega _,_,nat_omega _,rfl,
      (edge_iff base hnat hpair last bit _ _).mpr ⟨l,rfl,rfl⟩⟩

private theorem cons_number {n : ℕ} (s : Fin n → Bool) (bit : Bool) :
    word (output false bit (List.ofFn s)) = Dyadic.number (Fin.cons bit s) := by
  rw [← word_ofFn (Fin.cons bit s), List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

private theorem snoc_number {n : ℕ} (s : Fin n → Bool) (bit : Bool) :
    word (output true bit (List.ofFn s)) = Dyadic.number (Fin.snoc s bit) := by
  rw [← word_ofFn (Fin.snoc s bit), List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rfl

private def Bit (M Z O x i : ZFSet.{0}) : Prop :=
  ∃ g ∈ M, pair x i ∈ g ∧
    ∀ y ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, pair y j ∈ g →
      (j = nat 0 ∧ ∃ t ∈ ZFSet.omega, pair t y ∈ O) ∨
      ∃ k ∈ ZFSet.omega, ∃ t ∈ ZFSet.omega,
        Succ k j ∧ (pair t y ∈ Z ∨ pair t y ∈ O) ∧ pair t k ∈ g

private theorem split_word {b : Bool} {F x : ZFSet.{0}} {l : List Bool}
    (g : Graph false b F) (he : pair x (nat (word l)) ∈ F) :
    ∃ t, x = nat (word t) ∧ l = b :: t := by
  obtain ⟨t,eq⟩ := (g _).mp he
  obtain ⟨hx,hl⟩ := pair_inj.mp eq
  exact ⟨t,hx,word_inj (nat_injective hl)⟩

variable {Z O : ZFSet.{0}} (z : Graph false false Z) (o : Graph false true O)

include z o in
private theorem bit_sound (l : List Bool) (i : ℕ)
    (test : Bit M Z O (nat (word l)) (nat i)) : l[i]? = some true := by
  induction i generalizing l with
  | zero =>
    obtain ⟨g,_,e,H⟩ := test
    rcases H _ (nat_omega _) _ (nat_omega _) e with ⟨_,t,_,he⟩ | ⟨k,hk,_,_,hs,_⟩
    · obtain ⟨r,_,rfl⟩ := split_word o he
      exact List.getElem?_cons_zero
    · obtain ⟨j,rfl⟩ := omega_cases hk
      exact (Nat.succ_ne_zero j ((succ_iff _ _).mp hs)).elim
  | succ i ih =>
    obtain ⟨g,hg,e,H⟩ := test
    rcases H _ (nat_omega _) _ (nat_omega _) e with ⟨h0,_⟩ | ⟨k,hk,t,_,hs,he,hg'⟩
    · exact (Nat.succ_ne_zero i (nat_injective h0)).elim
    obtain ⟨j,rfl⟩ := omega_cases hk
    obtain rfl := Nat.succ.inj ((succ_iff _ _).mp hs)
    rcases he with he | he
    · obtain ⟨r,rfl,rfl⟩ := split_word z he
      rw [List.getElem?_cons_succ]
      exact ih r ⟨g,hg,hg',H⟩
    · obtain ⟨r,rfl,rfl⟩ := split_word o he
      rw [List.getElem?_cons_succ]
      exact ih r ⟨g,hg,hg',H⟩

include B hn z o in
private theorem bit_complete (l : List Bool) (i : ℕ) (he : l[i]? = some true) :
    Bit M Z O (nat (word l)) (nat i) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at he
    | cons b l =>
      obtain rfl := Option.some.inj (List.getElem?_cons_zero.symm.trans he)
      refine ⟨_,B.singleton (B.pair (hn _) (hn _)),mem_singleton.mpr rfl,?_⟩
      intro y _ j _ h'
      obtain ⟨rfl,rfl⟩ := pair_inj.mp (mem_singleton.mp h')
      exact .inl ⟨rfl,_,nat_omega (word l),(o _).mpr ⟨l,rfl⟩⟩
  | succ i ih =>
    cases l with
    | nil => simp at he
    | cons b l =>
      rw [List.getElem?_cons_succ] at he
      obtain ⟨g,hg,e,H⟩ := ih l he
      refine ⟨_,insert_mem B (B.pair (hn _) (hn _)) hg,mem_insert _ _,?_⟩
      intro y hy j hj h'
      rcases mem_insert_iff.mp h' with eq | h'
      · obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
        refine .inr ⟨_,nat_omega i,_,nat_omega (word l),(succ_iff _ _).mpr rfl,?_,
          mem_insert_of_mem _ e⟩
        cases b
        · exact .inl ((z _).mpr ⟨l,rfl⟩)
        · exact .inr ((o _).mpr ⟨l,rfl⟩)
      · rcases H y hy j hj h' with base | ⟨k,hk,t,ht,hs,edge,hg'⟩
        · exact .inl base
        · exact .inr ⟨k,hk,t,ht,hs,edge,mem_insert_of_mem _ hg'⟩

end PrefixSchema

variable {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ prefixSentences, s.Realize M []) (hp : ∀ s ∈ poolSentences, s.Realize M [])
    (hw : ZFSet.omega ∈ M)

include P hM h hp hw

/-- The exact domain of finite binary strings, with the two prefix maps. -/
theorem prefix_of_sentences :
    ∃ S ∈ M, (∀ k : ℕ, nat k ∈ S ↔ ∃ (n : ℕ) (s : Fin n → Bool), Dyadic.number s = k) ∧
    ∃ Z ∈ M, ∃ O ∈ M, ∀ (n : ℕ) (s : Fin n → Bool) (k : ℕ),
      (pair (nat (Dyadic.number s)) (nat k) ∈ Z ↔ Dyadic.number (Fin.cons false s) = k) ∧
      (pair (nat (Dyadic.number s)) (nat k) ∈ O ↔ Dyadic.number (Fin.cons true s) = k) := by
  obtain ⟨Z,hZ,z⟩ := build P hM h hp hw false false
  obtain ⟨O,hO,o⟩ := build P hM h hp hw false true
  obtain ⟨S,hS,d⟩ := domain P (hM.checkFragment P) hw hZ z
  refine ⟨S,hS,d,Z,hZ,O,hO,fun n s k => ?_⟩
  rw [at_word z s k,at_word o s k,cons_number,cons_number]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- The two children of every cylinder, obtained by appending the final bit. -/
theorem snoc_of_sentences :
    ∃ Z ∈ M, ∃ O ∈ M, ∀ (n : ℕ) (s : Fin n → Bool) (k : ℕ),
      (pair (nat (Dyadic.number s)) (nat k) ∈ Z ↔ Dyadic.number (Fin.snoc s false) = k) ∧
      (pair (nat (Dyadic.number s)) (nat k) ∈ O ↔ Dyadic.number (Fin.snoc s true) = k) := by
  obtain ⟨Z,hZ,z⟩ := build P hM h hp hw true false
  obtain ⟨O,hO,o⟩ := build P hM h hp hw true true
  refine ⟨Z,hZ,O,hO,fun n s k => ?_⟩
  rw [at_word z s k,at_word o s k,snoc_number,snoc_number]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- A bit outside the string is always absent, including for the empty string. -/
theorem bits_of_sentences :
    ∃ H ∈ M, ∀ (n : ℕ) (s : Fin n → Bool) (i : ℕ),
      pair (nat (Dyadic.number s)) (nat i) ∈ H ↔ ∃ hi : i < n, s ⟨i,hi⟩ = true := by
  obtain ⟨Z,hZ,z⟩ := build P hM h hp hw false false
  obtain ⟨O,hO,o⟩ := build P hM h hp hw false true
  have B := groundBase P (hM.base P)
  have hn (n) := P.down hw (nat_omega n)
  have bound := B.prod hw hw
  have hs : bitSep ∈ prefixSentences := by simp [prefixSentences]
  have ev := (realize_iff P (hM.base P) _ (prefixClosed _ hs)).mp (h _ hs)
  have sep : DecisionFormula.Separate M (prod ZFSet.omega ZFSet.omega) (fun e =>
      ∃ x ∈ ZFSet.omega, ∃ i ∈ ZFSet.omega, e = pair x i ∧ Bit M Z O x i) :=
    ev _ hw _ (hn 0) _ hZ _ hO _ bound
  obtain ⟨H,hH,spec⟩ := sep
  refine ⟨H,hH,fun n s i => ?_⟩
  rw [← word_ofFn s]
  have he := pair_mem_prod.mpr ⟨nat_omega (word (List.ofFn s)),nat_omega i⟩
  have bits : (List.ofFn s)[i]? = some true ↔ ∃ hi : i < n, s ⟨i,hi⟩ = true := by
    rw [List.getElem?_ofFn]
    by_cases hi : i < n
    · rw [dite_eq_left hi,Option.some.injEq]
      exact ⟨fun h' => ⟨hi,h'⟩,fun ⟨_,h'⟩ => h'⟩
    · simp [hi]
  rw [spec _ (P.down bound he),← bits]
  constructor
  · rintro ⟨_,x,_,j,_,eq,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact bit_sound z o _ _ t
  · exact fun hb => ⟨he,_,nat_omega _,_,nat_omega _,rfl,bit_complete B hn z o _ _ hb⟩

end IU1082.Conventional
