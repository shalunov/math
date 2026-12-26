import IU841Positive844
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}
open IU844 (Maps App Graph)
variable {i j k b Z D : M}

variable {S e : M}

theorem identifyRestriction (h : d.Inputs K) (hl : d.fair L)
    (common : d.AB L K T D Z) (finite : d.finite S) (sk : below S K)
    (off : Data.restrictOff K S D) (no : d.noHit L S) : d.largest K S := by
  have pr := protectedInputs h hl
  obtain ⟨R,lr⟩ := pr.comparison _ h.prior
  have sm : ∀ v, ap R d.Y v → le v d.I := fun _ e => lr.2.1 _ _ _ e h.prior.2
  have kill := Data.killCommon h hl (finiteOps h) (ideals h hl _ lr.1.1) lr.1.1
    lr.2.1 common (sublawTest h hl lr.1 sm common.1).1
  have rs := Data.supportedBound (finiteOps h) h.prior.1 lr.1.1 lr.2.1 off kill
  have same := Data.exhaust (finiteOps h) (regularity h) pr lr finite sk rs no
  have eq : R = S := by
    apply graphExt h.zf lr.1.1.1.1 finite.1.1
    intro A x
    constructor
    · intro ax
      obtain ⟨y,_,ay⟩ := finite.val (apTyped lr.1.1.1.1 ax).1
      exact (same _ _ _ ax ay).symm ▸ ay
    · intro ax
      obtain ⟨y,⟨_,ay⟩,_⟩ := lr.1.1.1.2 _ (apTyped finite.1.1 ax).1
      exact same _ _ _ ay ax ▸ ay
  exact eq ▸ lr

theorem tvWitness (h : d.Inputs K) (hl : d.fair L)
    (common : d.AB L K T D Z) (ke : ap K D e) (prob : d.prob d.Y R)
    (rep : d.represented R) : ∃ A, ap K A e ∧ ap R A d.O := by
  have sm : ∀ v, ap R d.Y v → le v d.I := by
    intro v yv
    rw [apUnique prob.1.1 yv prob.2]
    exact fun _ _ _ ia ib => by rw [apUnique h.unitCode.1.1 ia ib]; exact subRefl _
  have ae := (ideals h hl K h.prior.1).inter (Data.agreeMass h (finiteOps h) common ke)
    (sublawTest h hl rep sm common.1).1
  obtain ⟨_,_,⟨A,a,ax⟩,⟨B,b,by'⟩⟩ := h.witness hl ae
  obtain rfl := h.zf.unique a b
  exact ⟨A,ax,by'⟩

theorem sharpTV (h : d.Inputs K) (hl : d.fair L)
    (common : d.AB L K T D Z) (ke : ap K D e)
    (ls : d.largest K S) (sm : ap S d.Y m) (sum : d.plus m e d.I) :
    (∃ U, d.prob d.Y U ∧ d.represented U ∧ d.tv K U e) ∧
    ∀ U, d.prob d.Y U → d.represented U → ∃ v, d.tv K U v ∧ le e v := by
  have reg := regularity h
  have fin := finiteOps h
  have num := numeric h
  have add := addition h
  have bound (U : M) (pu : d.prob d.Y U) (ru : d.represented U) :
      ∃ v, d.tv K U v ∧ le e v := by
    obtain ⟨A,ae,az⟩ := tvWitness h hl common ke pu ru
    obtain ⟨v,tv⟩ := num.tvSup _ _ h.prior pu
    exact ⟨v,tv,tv.2.1 _ ⟨A,e,d.O,ae,az,.inr (plusZero h sum.2.1)⟩⟩
  refine ⟨?_,bound⟩
  obtain ⟨U,ru,pu,su⟩ := Data.fill h reg fin num add ls.1 sm sum
  obtain ⟨v,tv,ev⟩ := bound U pu ru
  refine ⟨U,pu,ru,h.anti tv.1 sum.2.1 (tv.2.2 _ sum.2.1 ?_) ev ▸ tv⟩
  rintro w ⟨A,x,y,ax,ay,dist⟩
  obtain ⟨r,⟨_,ar⟩,_⟩ := ls.1.1.1.2 _ (apTyped h.prior.1.1.1 ax).1
  exact num.box _ _ _ _ _
    (Data.massInterval reg fin add ls.1.1 h.prior ls.2.1 sm sum ar ax)
    (Data.massInterval reg fin add ls.1.1 pu su sm sum ar ay) dist
end
end IU841.Link
