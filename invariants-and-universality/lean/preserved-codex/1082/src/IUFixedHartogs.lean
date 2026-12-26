import IUOrdinal
import IUFragment

/-!
# Hartogs' construction for the internal countable ordinals

The proof uses relations on ω. A diagonal entry
marks each occupied index of a partial enumeration. The other entries
record membership of the corresponding values. The existing collapse of
these bits proves uniqueness, so ordinary functional Replacement applies.
-/

set_option autoImplicit false

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies
local infix:20 " ⟺ₘ " => equiv

namespace Hartogs

def transitiveF (a : Tm) : Fm :=
  Ab a fun x => Ab x fun y => y ∊ₘ a

def enumerationF (w a g : Tm) : Fm :=
  (Ab g fun e => Eb a fun x => Eb w fun i => e ≐ₘ pack x i) ∧ₘ
  (Ab a fun x => Eb w fun i => pack x i ∊ₘ g) ∧ₘ
  Ab w fun i => Ab a fun x => Ab a fun y =>
    pack x i ∊ₘ g ⟹ₘ pack y i ∊ₘ g ⟹ₘ x ≐ₘ y

def recordF (a g i j : Tm) : Fm :=
  Eb a fun x => Eb a fun y =>
    pack x i ∊ₘ g ∧ₘ pack y j ∊ₘ g ∧ₘ (i ≐ₘ j ∨ₘ x ∊ₘ y)

def readF (w r a : Tm) : Fm :=
  transitiveF a ∧ₘ (Ab a fun x => transitiveF x) ∧ₘ
    E fun g => enumerationF w a g ∧ₘ
      Ab w fun i => Ab w fun j => pack i j ∊ₘ r ⟺ₘ recordF a g i j

def restrictSep : Formula :=
  (A fun w => A fun b => A fun g => separate g fun e =>
    Eb b fun x => Eb w fun i => e ≐ₘ pack x i) 0

def relationSep : Formula :=
  (A fun w => A fun a => A fun g => A fun s => separate s fun e =>
    Eb w fun i => Eb w fun j => e ≐ₘ pack i j ∧ₘ recordF a g i j) 0

def domainSep : Formula :=
  (A fun w => A fun s => separate s fun r => E fun a => readF w r a) 0

def ordinalReplacement : Formula := (A fun w => replaceBy (readF w)) 0

end Hartogs

open Hartogs

def hartogsSentences : List Formula := [restrictSep, relationSep, domainSep, ordinalReplacement]

theorem hartogsClosed (s : Formula) (hs : s ∈ hartogsSentences) : s.Scoped 0 := by
  simp only [hartogsSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide

namespace Hartogs

def Trans (a : ZFSet.{0}) : Prop :=
  ∀ x ∈ a, ∀ y ∈ x, y ∈ a

def Enumeration (a g : ZFSet.{0}) : Prop :=
  (∀ e ∈ g, ∃ x ∈ a, ∃ i ∈ ZFSet.omega, e = pair x i) ∧
  (∀ x ∈ a, ∃ i ∈ ZFSet.omega, pair x i ∈ g) ∧
  ∀ i ∈ ZFSet.omega, ∀ x ∈ a, ∀ y ∈ a, pair x i ∈ g → pair y i ∈ g → x = y

def Record (a g i j : ZFSet.{0}) : Prop :=
  ∃ x ∈ a, ∃ y ∈ a, pair x i ∈ g ∧ pair y j ∈ g ∧ (i = j ∨ x ∈ y)

def Read (M r a : ZFSet.{0}) : Prop :=
  Trans a ∧ (∀ x ∈ a, Trans x) ∧
    ∃ g ∈ M, Enumeration a g ∧
      ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, pair i j ∈ r ↔ Record a g i j

variable {M a b g r : ZFSet.{0}}

theorem index {i : ZFSet.{0}} (hi : i ∈ ZFSet.omega) : ∃ n, nat n = i := by
  rw [omega_eq_nat_range] at hi
  exact ZFSet.mem_range.mp hi

theorem enumeration_iff : Enumeration a g ↔ Enumerates a g := by
  constructor
  · rintro ⟨ht,ho,hs⟩
    constructor
    · intro e he
      obtain ⟨x,hx,i,hi,eq⟩ := ht e he
      obtain ⟨n,rfl⟩ := index hi
      exact ⟨x,hx,n,eq⟩
    · intro x hx
      obtain ⟨i,hi,h⟩ := ho x hx
      obtain ⟨n,rfl⟩ := index hi
      exact ⟨n,h⟩
    · intro n x y hx hy
      obtain ⟨u,hu,_,_,h⟩ := ht _ hx
      obtain ⟨v,hv,_,_,k⟩ := ht _ hy
      exact hs _ (nat_omega n) x ((pair_inj.mp h).1.symm ▸ hu)
        y ((pair_inj.mp k).1.symm ▸ hv) hx hy
  · intro H
    refine ⟨?_,?_,?_⟩
    · intro e he
      obtain ⟨x,hx,n,h⟩ := H.typed e he
      exact ⟨x,hx,_,nat_omega n,h⟩
    · intro x hx
      obtain ⟨n,h⟩ := H.onto x hx
      exact ⟨_,nat_omega n,h⟩
    · intro i hi x _ y _
      obtain ⟨n,rfl⟩ := index hi
      exact H.single

theorem read_iff : Read M r a ↔ a.IsOrdinal ∧ ∃ g ∈ M, Enumerates a g ∧
    ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, pair i j ∈ r ↔ Record a g i j := by
  rw [isOrdinal_iff_forall_mem_isTransitive, and_assoc]
  simp only [Read, enumeration_iff]
  rfl

theorem same_domain (A : Enumerates a g) (B : Enumerates b g) : a ⊆ b := by
  intro x hx
  obtain ⟨n,hn⟩ := A.onto x hx
  obtain ⟨y,hy,_,eq⟩ := B.typed _ hn
  exact (pair_inj.mp eq).1.symm ▸ hy

theorem read_unique (ha : Read M r a) (hb : Read M r b) : a = b := by
  obtain ⟨oa,g,_,hg,rg⟩ := read_iff.mp ha
  obtain ⟨ob,k,_,hk,rk⟩ := read_iff.mp hb
  have bits : Counted.bits a g = Counted.bits b k := by
    funext n
    obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
    change Counted.bits a g (Nat.pair i j) = Counted.bits b k (Nat.pair i j)
    rw [Bool.eq_iff_iff, Counted.bits_true, Counted.bits_true]
    have hr := (rg _ (nat_omega i) _ (nat_omega j)).symm.trans
      (rk _ (nat_omega i) _ (nat_omega j))
    simpa only [Record, Counted.records, nat_injective.eq_iff] using hr
  have graphs : ∀ (x y : ℕ → Bool), x = y →
      ∀ u v, Counted.collapsedGraph x u = Counted.collapsedGraph y v := by
    rintro x _ rfl _ _
    rfl
  have G := Counted.collapsed_enumerates oa hg
  have K := Counted.collapsed_enumerates ob hk
  rw [graphs _ _ bits _ (Counted.bits_wf hk)] at G
  exact subset_antisymm (same_domain G K) (same_domain K G)

variable (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ hartogsSentences, s.Realize M []) (hw : ZFSet.omega ∈ M)

include P hM h in
theorem evaluate (s : Formula) (hs : s ∈ hartogsSentences) : s.eval M [] :=
  (realize_iff P (hM.base P) s (hartogsClosed s hs)).mp (h s hs)

include P hM h hw

theorem restrict_counted (hb : b ∈ M) (sub : b ⊆ a) (ha : Counted M a) : Counted M b := by
  obtain ⟨g,hg,G⟩ := ha
  have S := evaluate P hM h restrictSep (.head _)
  have sep : DecisionFormula.Separate M g
      (fun e => ∃ x ∈ b, ∃ i ∈ ZFSet.omega, e = pair x i) := S _ hw b hb g hg
  obtain ⟨d,hd,spec⟩ := sep
  have subg : d ⊆ g := fun _ he => ((spec _ (P.down hd he)).mp he).1
  refine ⟨d,hd,?_⟩
  constructor
  · intro e he
    obtain ⟨x,hx,i,hi,eq⟩ := ((spec _ (P.down hd he)).mp he).2
    obtain ⟨n,rfl⟩ := index hi
    exact ⟨x,hx,n,eq⟩
  · intro x hx
    obtain ⟨n,hn⟩ := G.onto x (sub hx)
    exact ⟨n,(spec _ (P.down hg hn)).mpr ⟨hn,x,hx,_,nat_omega n,rfl⟩⟩
  · exact fun hx hy => G.single (subg hx) (subg hy)

theorem encoded (ha : a ∈ M) (oa : a.IsOrdinal) (ca : Counted M a) :
    ∃ r ∈ M, r ⊆ prod ZFSet.omega ZFSet.omega ∧ Read M r a := by
  obtain ⟨g,hg,G⟩ := ca
  have S := evaluate P hM h relationSep (.tail _ (.head _))
  have hW := (hM.checkFragment P).prod hw hw
  have sep : DecisionFormula.Separate M (prod ZFSet.omega ZFSet.omega)
      (fun e => ∃ i ∈ ZFSet.omega, ∃ j ∈ ZFSet.omega,
        e = pair i j ∧ Record a g i j) := S _ hw a ha g hg _ hW
  obtain ⟨r,hr,spec⟩ := sep
  refine ⟨r,hr,fun _ he => ((spec _ (P.down hr he)).mp he).1,
    read_iff.mpr ⟨oa,g,hg,G,?_⟩⟩
  intro i hi j hj
  have hp : pair i j ∈ prod ZFSet.omega ZFSet.omega := mem_prod.mpr ⟨i,hi,j,hj,rfl⟩
  rw [spec _ (P.down hW hp)]
  constructor
  · rintro ⟨_,u,_,v,_,eq,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact t
  · exact fun t => ⟨hp,i,hi,j,hj,rfl,t⟩

/-- The range of the decoding relation collects exactly the ordinals
whose partial enumerations belong to the given transitive set. -/
theorem collect : ∃ A ∈ M, ∀ a ∈ M, a ∈ A ↔ a.IsOrdinal ∧ Counted M a := by
  obtain ⟨u,hu,power⟩ := (hM.base P).internal_power P ((hM.checkFragment P).prod hw hw)
  have S := evaluate P hM h domainSep (.tail _ (.tail _ (.head _)))
  have sep : DecisionFormula.Separate M u (fun r => ∃ a ∈ M, Read M r a) := S _ hw u hu
  obtain ⟨d,hd,dom⟩ := sep
  have R := evaluate P hM h ordinalReplacement (.tail _ (.tail _ (.tail _ (.head _))))
  have replace : CheckFormula.Replace M (Read M) := R _ hw
  have functional : ∀ r ∈ d, ∃ a ∈ M, Read M r a ∧ ∀ b ∈ M, Read M r b → b = a := by
    intro r hr
    obtain ⟨a,ha,t⟩ := ((dom r (P.down hd hr)).mp hr).2
    exact ⟨a,ha,t,fun _ _ w => read_unique w t⟩
  obtain ⟨A,hA,spec⟩ := replace d hd functional
  refine ⟨A,hA,?_⟩
  intro a ha
  rw [spec a ha]
  constructor
  · rintro ⟨r,_,t⟩
    obtain ⟨oa,g,hg,G,_⟩ := read_iff.mp t
    exact ⟨oa,g,hg,G⟩
  · rintro ⟨oa,ca⟩
    obtain ⟨r,hr,sub,t⟩ := encoded P hM h hw ha oa ca
    exact ⟨r,(dom r hr).mpr ⟨(power r hr).mpr sub,a,ha,t⟩,t⟩

end Hartogs

theorem omega_one_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ hartogsSentences, s.Realize M []) (hw : ZFSet.omega ∈ M) :
    ∃ a, FirstUncountable M a := by
  obtain ⟨A,hA,spec⟩ := Hartogs.collect P hM h hw
  have members : ∀ a ∈ A, a.IsOrdinal ∧ Counted M a :=
    fun a ha => (spec a (P.down hA ha)).mp ha
  have oa : A.IsOrdinal := by
    apply isOrdinal_iff_forall_mem_isOrdinal.mpr
    refine ⟨?_,fun a ha => (members a ha).1⟩
    intro a ha b hb
    have hB := P.down (P.down hA ha) hb
    obtain ⟨o,c⟩ := members a ha
    exact (spec b hB).mpr ⟨o.mem hb,restrict_counted P hM h hw hB (o.subset_of_mem hb) c⟩
  exact ⟨A,hA,oa,fun c => mem_irrefl A ((spec A hA).mpr ⟨oa,c⟩),
    fun a ha => (members a ha).2⟩

end IU1082.Conventional
