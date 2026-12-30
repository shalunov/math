import RelayMarkedTypeNative
import RelayGStarTypedNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/- Local providers for the eight fields of RoundFields.
The unchanged LiteralRawEdge checks this code by reduction. -/
def RoundCode (M : ZFCModel.{0}) (n l k t u w x s : M.obj) : M.obj :=
  M.ordered n (M.ordered l (M.ordered k (M.ordered t
    (M.ordered u (M.ordered w (M.ordered x s))))))

def packet (r : GStarRound M) := RoundCode M r.n r.l r.k r.t r.u r.w r.x r.s

theorem packet_inj {r q : GStarRound M} (e : packet r = packet q) : r = q := by
  obtain ⟨n,l,k,t,u,w,x,s⟩ := r
  obtain ⟨n',l',k',t',u',w',x',s'⟩ := q
  change RoundCode M n l k t u w x s = RoundCode M n' l' k' t' u' w' x' s' at e
  unfold RoundCode at e
  obtain ⟨eq1,e1⟩ := ordered_inj (M:=M) e
  obtain ⟨eq2,e2⟩ := ordered_inj (M:=M) e1
  obtain ⟨eq3,e3⟩ := ordered_inj (M:=M) e2
  obtain ⟨eq4,e4⟩ := ordered_inj (M:=M) e3
  obtain ⟨eq5,e5⟩ := ordered_inj (M:=M) e4
  obtain ⟨eq6,e6⟩ := ordered_inj (M:=M) e5
  obtain ⟨eq7,eq8⟩ := ordered_inj (M:=M) e6
  subst n' l' k' t' u' w' x' s'
  rfl

theorem gstar_mark_reads {Marks Requests Codes C S g T key : M.obj}
    (mm : M.Map Marks Requests Codes) (truth : typeTruth M C S g T)
    (req : M.mem key Requests) (reg : M.mem (M.app Marks key) C) :
    (∃ c, M.atPair Marks key c ∧ M.mem c T) ↔ M.mem (M.ordered (M.app Marks key) g) S := by
  constructor
  · rintro ⟨c,e,h⟩
    rw [map_at mm e]
    exact ((truth _).mp h).2
  · exact fun h => ⟨_,(mm.2 _ req).2,(truth _).mpr ⟨reg,h⟩⟩

theorem gstar_history_track {A B C f g : M.obj} (fm : M.Map f A B) (gm : M.Map g B C) :
    ∃ r, M.Map r A C ∧ ∀ i, M.mem i A → M.app r i = M.app g (M.app f i) := by
  obtain ⟨r,rel⟩ := M.relate A C (push f (M.env g))
    (fun s => ∃ j, M.atPair (s 2) (s 0) j ∧ M.atPair (s 3) j (s 1)) (by sets16410)
  change M.Rel A C r (fun i x => ∃ j, M.atPair f i j ∧ M.atPair g j x) at rel
  obtain ⟨rm,read⟩ := rel.map (by
    intro i hi
    have v := fm.2 _ hi
    have w := gm.2 _ v.1
    refine ⟨_,w.1,⟨_,v.2,w.2⟩,?_⟩
    rintro z _ ⟨j,ij,jz⟩
    rw [map_at fm ij]
    exact (map_at gm jz).symm)
  refine ⟨r,rm,fun i hi => ?_⟩
  obtain ⟨j,e,t⟩ := read _ hi
  rw [map_at fm e,map_at gm t]

inductive ReadSlot where
  | target | inputType | len | subtype | raw

def ReadSlot.get (a : ReadSlot) (r : GStarRound M) : M.obj :=
  match a with
  | .target => r.t
  | .inputType => r.u
  | .len => r.k
  | .subtype => r.w
  | .raw => r.x

def ReadsSlot (M : ZFCModel.{0}) (slot : ReadSlot) (a y : M.obj) :=
  ∃ r : GStarRound M, a = packet r ∧ y = slot.get r

private def Slots (M : ZFCModel.{0}) (slot : ReadSlot) (a y : M.obj) :=
  ∃ n l k t u w x s p q b c d e, p = M.ordered x s ∧ q = M.ordered w p ∧
    b = M.ordered u q ∧ c = M.ordered t b ∧ d = M.ordered k c ∧ e = M.ordered l d ∧
    a = M.ordered n e ∧ y = slot.get (M:=M) ⟨n,l,k,t,u,w,x,s⟩

theorem round_reader (slot : ReadSlot) (A C : M.obj)
    (stock : ∀ a, M.mem a A → ∃ r : GStarRound M, a = packet r ∧ M.mem (slot.get r) C) :
    ∃ F, M.Rel A C F (ReadsSlot M slot) ∧ M.Map F A C := by
  obtain ⟨F,rel⟩ := M.relate A C (M.env A) (fun s => Slots M slot (s 0) (s 1))
    (by cases slot <;> simp only [Slots,ReadSlot.get] <;> sets16410)
  change M.Rel A C F (Slots M slot) at rel
  have rr : M.Rel A C F (ReadsSlot M slot) := by
    refine ⟨rel.1,fun a y ha hy => (rel.2 _ _ ha hy).trans ⟨?_,?_⟩⟩
    · rintro ⟨n,l,k,t,u,w,x,s,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,e,h⟩
      exact ⟨⟨n,l,k,t,u,w,x,s⟩,e,h⟩
    · rintro ⟨r,rfl,rfl⟩
      exact ⟨r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨F,rr,(rr.map ?_).1⟩
  intro a ha
  obtain ⟨r,rfl,c⟩ := stock _ ha
  refine ⟨_,c,⟨r,rfl,rfl⟩,?_⟩
  rintro y _ ⟨q,e,rfl⟩
  exact congrArg slot.get (packet_inj e).symm

theorem round_reader_exact {slot : ReadSlot} {A C F : M.obj} {r : GStarRound M}
    (rel : M.Rel A C F (ReadsSlot M slot)) (fm : M.Map F A C) (hp : M.mem (packet r) A) :
    M.app F (packet r) = slot.get r := by
  obtain ⟨q,eq,h⟩ := (rel.2 _ _ hp (fm.2 _ hp).1).mp (fm.2 _ hp).2
  exact h.trans (congrArg slot.get (packet_inj eq).symm)

end IU13B2.Dyadic.InternalTree.Loom
