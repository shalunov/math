import IUActualGround

/-!
# The internal power set after valuation

Close the condition coordinate of a name downwards. Every ground
subname then has value contained in the original value. Conversely
take the intersection with another value by atomic Separation.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace Power
local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both

def belowSep : Formula :=
  (A fun c => A fun o => A fun t => A fun a => A fun s =>
    separate s fun e => Eb t fun x => Eb c fun q => Eb c fun p =>
      e ≐ₘ pack x q ∧ₘ pack x p ∊ₘ a ∧ₘ pack q p ∊ₘ o) 0

def memberSep : Formula :=
  (A fun c => A fun o => A fun b => A fun d =>
    separate d fun e => E fun x => Eb c fun q =>
      e ≐ₘ pack x q ∧ₘ forcesMem c o q x b) 0
end Power

open Power
def powerSentences : List Formula := [belowSep, memberSep]
theorem powerClosed (s : Formula) (hs : s ∈ powerSentences) : s.Scoped 0 := by
  simp only [powerSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl <;> decide

variable {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ powerSentences, s.Realize M []) {G : Set P.Conditions}
    (hG : Generic P G) {a b d : ZFSet.{0}}

namespace Power

def Below (a d : ZFSet.{0}) : Prop :=
  ∀ e, e ∈ d ↔ ∃ (x : ZFSet.{0}) (q p : P.Conditions),
    e = pair x q.val ∧ pair x p.val ∈ a ∧ P.le q p

theorem Below.subname (hd : Below P a d) (ha : HereditaryName P a)
    (sub : b ⊆ d) : HereditaryName P b := by
  apply (hereditaryName_iff P _).mpr
  intro e he
  obtain ⟨x,q,p,rfl,hx,_⟩ := (hd e).mp (sub he)
  exact ⟨x,q,rfl,hereditary_child P ha hx⟩

include hG in
theorem Below.subvalue (hd : Below P a d) (sub : b ⊆ d) :
    val P G b ⊆ val P G a := by
  intro z hz
  obtain ⟨x,q,hx,hq,rfl⟩ := (mem_val P G b z).mp hz
  obtain ⟨y,r,p,he,hy,hr⟩ := (hd _).mp (sub hx)
  obtain ⟨rfl,hqr⟩ := pair_inj.mp he
  have eq : q = r := Subtype.ext hqr
  subst r
  exact (mem_val P G _ _).mpr ⟨x,p,hy,hG.upward hq hr,rfl⟩

include hM h
theorem below_exists (ha : a ∈ M) : ∃ d ∈ M, Below P a d := by
  have hs : belowSep ∈ powerSentences := .head _
  have sep : ∀ c ∈ M, ∀ o ∈ M, ∀ t ∈ M, ∀ a' ∈ M, ∀ s ∈ M, ∃ D ∈ M,
      ∀ e ∈ M, e ∈ D ↔ e ∈ s ∧ ∃ x ∈ t, ∃ q ∈ c, ∃ p ∈ c,
      e = pair x q ∧ pair x p ∈ a' ∧ pair q p ∈ o :=
    (realize_iff P (hM.base P) _ (powerClosed _ hs)).mp (h _ hs)
  have B := hM.checkFragment P
  have ht := B.sUnion (B.sUnion ha)
  have hp := B.prod ht P.carrier_mem
  obtain ⟨D,hD,spec⟩ := sep _ P.carrier_mem _ P.order_mem _ ht _ ha _ hp
  refine ⟨D,hD,fun e => ?_⟩
  constructor
  · intro he
    obtain ⟨_,x,_,q,hq,p,hm,H⟩ := (spec _ (P.down hD he)).mp he
    exact ⟨x,⟨q,hq⟩,⟨p,hm⟩,H⟩
  · rintro ⟨x,q,p,rfl,hx,hle⟩
    have mem := pair_mem_prod.mpr ⟨child_bound hx,q.property⟩
    exact (spec _ (P.down hp mem)).mpr ⟨mem,x,child_bound hx,_,q.property,_,p.property,
      rfl,hx,hle⟩

include hG in
theorem normalize (ha : a ∈ M) (hb : b ∈ M) (hd : d ∈ M)
    (bd : Below P a d) (sub : val P G b ⊆ val P G a) :
    ∃ u ∈ M, u ⊆ d ∧ val P G u = val P G b := by
  have hs : memberSep ∈ powerSentences := .tail _ (.head _)
  have sep : ∀ c ∈ M, ∀ o ∈ M, ∀ t ∈ M, ∀ D ∈ M, ∃ u ∈ M, ∀ e ∈ M,
      e ∈ u ↔ e ∈ D ∧ ∃ x ∈ M, ∃ q ∈ c, e = pair x q ∧ DecisionFormula.Member M c o q x t :=
    (realize_iff P (hM.base P) _ (powerClosed _ hs)).mp (h _ hs)
  obtain ⟨u,hu,spec⟩ := sep _ P.carrier_mem _ P.order_mem _ hb _ hd
  refine ⟨u,hu,fun {e} he => ((spec e (P.down hu he)).mp he).1,?_⟩
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,q,hx,hq,rfl⟩ := (mem_val P G u z).mp hz
    obtain ⟨_,w,hw,r,_,he,H⟩ := (spec _ (P.down hu hx)).mp hx
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    exact (ground_atomic_mem P hM hG hw hb).mpr
      ⟨q,hq,(DecisionFormula.member_iff P (hM.eqFragment P) q hw hb).mp H⟩
  · intro hz
    obtain ⟨x,p,hx,hp,rfl⟩ := (mem_val P G a z).mp (sub hz)
    have hm := P.child_mem ha hx
    obtain ⟨q,hq,hf⟩ := (ground_atomic_mem P hM hG hm hb).mp hz
    obtain ⟨r,hr,hrp,hrq⟩ := hG.directed hp hq
    have he := (bd _).mpr ⟨x,r,p,rfl,hx,hrp⟩
    apply (mem_val P G u _).mpr
    refine ⟨x,r,(spec _ (P.down hd he)).mpr ⟨he,x,hm,_,r.property,rfl,?_⟩,hr,rfl⟩
    exact (DecisionFormula.member_iff P (hM.eqFragment P) r hm hb).mpr
      (atomicForcesMem_mono hrq hf)

end Power

include hM h hG in
theorem extension_power :
    ∀ x ∈ extension P G, ∃ Y ∈ extension P G, ∀ z ∈ extension P G, z ∈ Y ↔ z ⊆ x := by
  intro x hx
  obtain ⟨a,ha,hn,rfl⟩ := (mem_extension P G _).mp hx
  obtain ⟨D,hD,hd⟩ := below_exists P hM h ha
  obtain ⟨U,hU,spec⟩ := (hM.base P).internal_power P hD
  let W := prod U P.carrier
  have hW := (hM.checkFragment P).prod hU P.carrier_mem
  have hnW : HereditaryName P W := by
    apply (hereditaryName_iff P _).mpr
    intro e he
    obtain ⟨u,hu,p,hp,rfl⟩ := mem_prod.mp he
    exact ⟨u,⟨p,hp⟩,rfl,Below.subname P hd hn ((spec u (P.down hU hu)).mp hu)⟩
  refine ⟨val P G W,(mem_extension P G _).mpr ⟨W,hW,hnW,rfl⟩,?_⟩
  intro z hz
  constructor
  · intro he
    obtain ⟨u,p,hp,_,rfl⟩ := (mem_val P G W z).mp he
    have hu := (pair_mem_prod.mp hp).1
    exact Below.subvalue P hG hd ((spec _ (P.down hU hu)).mp hu)
  · intro sub
    obtain ⟨b,hb,_,rfl⟩ := (mem_extension P G z).mp hz
    obtain ⟨u,hu,hsub,eq⟩ := normalize P hM h hG ha hb hD hd sub
    obtain ⟨p,hp⟩ := hG.nonempty
    exact (mem_val P G W _).mpr
      ⟨u,p,pair_mem_prod.mpr ⟨(spec u hu).mpr hsub,p.property⟩,hp,eq.symm⟩

end IU1082.Conventional
