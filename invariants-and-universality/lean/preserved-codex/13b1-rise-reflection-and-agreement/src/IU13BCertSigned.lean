import IU13BCertGraph

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


def Verdict (M : ZFCModel.{0}) (yes : Bool) (E p a b : M.obj) :=
  if yes then Belongs M E p a b else Omits M E p a b

theorem lower_mem (h : Belongs M L.edges p a b) (l : Refines P q p) :
    Belongs M L.edges q a b :=
  (belongs_iff L l.1).mpr (((belongs_iff L l.2.1).mp h).mono l)

theorem lower_sign (yes : Bool) (h : Verdict M yes L.edges p a b) (l : Refines P q p) :
    Verdict M yes L.edges q a b := by
  cases yes
  · apply (omits_iff L).mpr
    exact fun _ v => (omits_iff L).mp h _ ((L.edge _ _).mpr (((L.edge _ _).mp v).trans l))
  exact lower_mem L h l

theorem holds_mem (a b : M.obj) :
    g.mem (g.name a) (g.name b) ↔ ∃ p ∈ G, Belongs M L.edges p a b :=
  satisfaction L g (.mem 0 1) (push a (M.env b))

theorem holds_sign (yes : Bool) (a b : M.obj) :
    sign yes (g.mem (g.name a) (g.name b)) ↔ ∃ p ∈ G, Verdict M yes L.edges p a b := by
  cases yes
  · change (¬g.mem (g.name a) (g.name b)) ↔ ∃ p ∈ G, Omits M L.edges p a b
    rw [holds_mem L g]
    constructor
    · intro n
      obtain ⟨p,hp,k⟩ := g.decide (push a (M.env b)) (.mem 0 1)
      refine ⟨p,hp,(omits_iff L).mpr ?_⟩
      have no := k.resolve_left fun m => n ⟨_,hp,(belongs_iff L (g.valid _ hp)).mpr m⟩
      exact fun q e h => no _ ((L.edge _ _).mp e) ((belongs_iff L ((L.edge _ _).mp e).1).mp h)
    rintro ⟨p,hp,n⟩ ⟨q,hq,h⟩
    obtain ⟨r,_,l,k⟩ := g.directed _ hp _ hq
    exact (omits_iff L).mp n _ ((L.edge _ _).mpr l) (lower_mem L h k)
  exact holds_mem L g a b

def Record (M : ZFCModel.{0}) (yes : Bool) (C E r K f U b x y t : M.obj) :=
  ∃ u v p i j, Checked M C x u ∧ Checked M C y v ∧ M.mem t C ∧ M.atPair E t p ∧
    i = rawOrderedName M p u v ∧ j = rawOrderedName M p b u ∧
    Belongs M E t r K ∧ Belongs M E t i f ∧ Verdict M yes E t j U

theorem sound {yes : Bool} (ht : t ∈ G)
    (c : Record M yes L.carrier L.edges r K f U b x y t) :
    Ask L g yes r K f U b x y := by
  obtain ⟨u,v,p,_,_,hu,hv,_,e,rfl,rfl,h₁,h₂,h₃⟩ := c
  have hp := g.weaker _ ht _ ((L.edge _ _).mp e)
  have m := (holds_mem L g _ _).mpr ⟨_,ht,h₂⟩
  have n := (holds_sign L g yes _ _).mpr ⟨_,ht,h₃⟩
  rw [raw_ordered L g hp] at m n
  unfold Ask
  rw [check_eq L g hu,check_eq L g hv]
  exact ⟨(holds_mem L g _ _).mpr ⟨_,ht,h₁⟩,m,n⟩

theorem complete {yes : Bool} (h : Ask L g yes r K f U b x y) :
    ∃ t ∈ G, Record M yes L.carrier L.edges r K f U b x y t := by
  obtain ⟨u,hu⟩ := labels_total M L.carrier x
  obtain ⟨v,hv⟩ := labels_total M L.carrier y
  unfold Ask at h
  rw [check_eq L g hu,check_eq L g hv] at h
  obtain ⟨p,hp,l⟩ := (holds_mem L g r K).mp h.1
  obtain ⟨q,hq,m⟩ := (holds_mem L g (rawOrderedName M p u v) f).mp (by
    rw [raw_ordered L g hp]; exact h.2.1)
  obtain ⟨s,hs,n⟩ := (holds_sign L g yes (rawOrderedName M p b u) U).mp (by
    rw [raw_ordered L g hp]; exact h.2.2)
  obtain ⟨w,hw,a,d⟩ := g.directed _ hp _ hq
  obtain ⟨t,ht,j,k⟩ := g.directed _ hw _ hs
  exact ⟨t,ht,u,v,p,_,_,hu,hv,(L.valid _).mpr j.1,(L.edge _ _).mpr (j.trans a),rfl,rfl,
    lower_mem L l (j.trans a),lower_mem L m (j.trans d),lower_sign L yes n k⟩

theorem record_iff [Countable M.obj] (yes : Bool) (r K f U b x y : M.obj) :
    (∃ t, Record M yes L.carrier L.edges r K f U b x y t) ↔
    Can M yes L.carrier L.edges r K f U b x y := by
  rw [can_iff L]
  constructor
  · rintro ⟨t,h⟩
    have v : M.mem t L.carrier := by
      obtain ⟨_,_,_,_,_,_,_,m,_⟩ := h
      exact m
    obtain ⟨G,g,m⟩ := generate P ((L.valid _).mp v)
    exact ⟨G,g,sound L g m h⟩
  rintro ⟨G,g,h⟩
  obtain ⟨t,_,k⟩ := complete L g h
  exact ⟨t,k⟩

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
