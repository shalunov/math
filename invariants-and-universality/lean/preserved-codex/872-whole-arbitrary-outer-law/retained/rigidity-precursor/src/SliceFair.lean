import SliceWords
namespace IU872.ZF.To823
open IU823FO
noncomputable section
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {O Z w : X} {k n : N (face z)}

theorem seen_bank (code : ∀ i s, z.ops.App Z i s ↔ E i z.ops.N ∧ z.model.SliceBank O i s)
    (e : IU881.seen (face z) Z w n) : z.model.SliceBank O n.v w := by
  obtain ⟨sub,i,le,s,hit,_,agree⟩ := e
  have bank := ((code _ _).mp hit).2
  refine ⟨sub,fun t ht c => bank.2 t ht ?_⟩
  intro j hj
  have u : E j n.v := by
    rcases le with rfl|le
    · exact hj
    · exact (z.model.nat_props n.ok).2 i.v le j hj
  exact (agree j hj).symm.trans (c _ u)

theorem budget_of_cap (cap : z.model.PrefixCap k.v z.model.tape O)
    (code : ∀ i s, z.ops.App Z i s ↔ E i z.ops.N ∧ z.model.SliceBank O i s) :
    IU881.budget (face z) Z k := by
  intro m
  obtain ⟨A,f,a,inj⟩ := z.model.slice_caps cap k.ok m.ok (plus k m).ok (plus_trace z k m)
  have good (w) (e : IU881.seen (face z) Z w (plus k m)) :
      E (read (face z) f w) (z.ops.pow m.v) ∧ z.ops.App f w (read (face z) f w) := by
    obtain ⟨v,hv,wv,_⟩ := inj.1.2 _ ((a _).mpr (seen_bank z code e))
    rw [read_app z inj.1 wv]
    exact ⟨hv,wv⟩
  refine ⟨f,fun w e => z.model.pow.mp (good w e).1,?_⟩
  intro v w hv hw eq
  have p := (good v hv).2
  rw [eq] at p
  exact inj.2 _ _ _ p (good w hw).2

theorem fair_of_full {P : X → Prop} {Q : Real (face z) → Prop}
    (full : z.model.TapeFull P)
    (pull : ∀ r t, Reads z r t → P t → Q r) :
    IU881.Fair (face z) Q := by
  intro k
  obtain ⟨O,cap,all⟩ := full k.v k.ok
  obtain ⟨Z,code⟩ := z.model.slice_code O
  refine ⟨Z,budget_of_cap z (k:=k) cap code,?_⟩
  intro r no
  obtain ⟨t,rt⟩ := real_tape z r
  have ht : E t O := Classical.byContradiction fun e => no (pull r t rt (all _ rt.1 e))
  obtain ⟨n,w,hn,bank,readw⟩ := z.model.slice_cover cap ht
  refine ⟨⟨n,hn⟩,w,(code n w).mpr ⟨hn,bank⟩,bank.1,?_⟩
  intro i hi
  exact (reads_bit z rt i ((z.model.nat_props hn).1 i hi)).trans (readw i hi).symm

theorem maps_iff_fun (A B f : X) :
    IU881.Maps (face z) A B f ↔ z.ops.IsFun f A B := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := (a _).mp ht
      exact ⟨x,_,hx,b x hx,rfl⟩
    · intro x hx
      refine ⟨_,b x hx,(a _).mpr ⟨x,hx,rfl⟩,?_⟩
      intro y e
      obtain ⟨u,_,eq⟩ := (a _).mp e
      obtain ⟨rfl,d⟩ := z.model.op_inj.mp eq
      exact d
  · intro g
    constructor
    · intro t
      constructor
      · intro ht
        obtain ⟨x,y,hx,_,rfl⟩ := g.1 _ ht
        exact ⟨x,hx,congrArg (z.ops.op x) (read_app z g (show z.ops.App f x y from ht)).symm⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨_,_,e,_⟩ := g.2 _ hx
        rw [read_app z g e]
        exact e
    · intro x hx
      obtain ⟨_,hy,e,_⟩ := g.2 _ hx
      rw [read_app z g e]
      exact hy
end
end IU872.ZF.To823
