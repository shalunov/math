import IU4101PathTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

/-- Transport of the literal addressed evaluator. Neither its values
nor any equality test on these values is an input to the argument. -/
theorem evaluationUp (H : ZF V) (h : ZF U) (e : Initial i)
    {w a L W P C E Q A G K M D J : U} {C' E' Q' G' K' M' : V}
    (ha : ord a) (ha' : ord (i a)) (tw : tower w a L C E Q)
    (tw' : tower (i w) (i a) (i L) C' E' Q') (lad : ladder (i w) (i a) (i L))
    (lay : RawAddressLayout w a L W P) (tags : TagTrace i G K M G' K' M')
    (raw : RawAddressData w a D) (ev : RawEvaluation w C a L W A G K M P D J) :
    RawEvaluation (i w) C' (i a) (i L) (i W) (i A) G' K' M' (i P) (i D) (i J) := by
  have up (j : U) (ja : j ∈ a) := (towerAbsolute H h e tw tw' lad ha' (.inl ja)).1
  refine ⟨e.graphUp ev.1 (fun _ m => (e.mem _ _).mpr m) (fun _ _ => trivial)
    (fun x => (e.down a x).mp),?_⟩
  intro k y ka ky
  obtain ⟨l,f,v,rfl,rfl⟩ := e.back ky
  have la := (e.mem _ _).mp ka
  obtain ⟨R,pr,gf,st⟩ := ev.2 l f la v
  refine ⟨i R,pastUp e pr,rankedUp e (up l la) gf,.inr ⟨ka,?_⟩⟩
  rcases st with ⟨rfl,_⟩|⟨_,⟨z,v'⟩|⟨j,sj,s⟩|⟨ll,p,d,t⟩⟩
  · exact (irref h _ la).elim
  · exact .inl ⟨(e.voidAbs _).mpr z,e.valUp v'⟩
  · obtain ⟨p,masks,prev,g,r,d,vp,vd,vr,vg,vk,va,s'⟩ := s
    obtain ⟨g',vg',left⟩ := tags.left _ _ vg
    obtain ⟨r',vk',right⟩ := tags.right _ _ vk
    have mr : fam R (el l) := by
      have q := familyPast ev.1 pr
      have eq : (fun x => x ∈ l ∧ el a x) = el l := funext fun x =>
        propext ⟨And.left,fun m => ⟨m,ha.1 _ la _ m⟩⟩
      exact eq ▸ q
    have good (r₀ q : U) (m : val R r₀ q) : RankedRoster w C r₀ q := by
      obtain ⟨_,val'⟩ := (valPast pr).mp m
      obtain ⟨_,_,rank,_⟩ := ev.2 r₀ q (typed ev.1 val').1 val'
      exact rank
    exact .inr (.inl ⟨i j,(e.succAbs _ _).mpr sj,_,_,_,g',r',_,e.valUp vp,e.valUp vd,
      e.valUp vr,vg',vk',e.valUp va,rosterUp H h e (up l la) (up j (ha.1 _ la _ (succMem sj)))
        (lay.plan _ _ _ vp sj) mr good (singleGraph (raw.successor _ _ _ vd sj)) tags.uniqueLift
        (tags.uniqueLeft _ _ vg) (tags.uniqueRight _ _ vk) tags.lift left right s'⟩)
  · exact .inr (.inr ⟨(e.limAbs _).mpr ll,_,e.valUp d,
      limitUp H h e (up l la) (singleGraph (raw.limit _ _ d ll)) t⟩)

structure Computed (w a L W P C E A G K M X B R : V) : Prop where
  raw : ∀ x, x ∈ X ↔ RawAddressData w a x
  layout : RawAddressLayout w a L W P
  family : fam B (el X)
  eval : ∀ x y, val B x y ↔ x ∈ X ∧ RawEvaluation w C a L W A G K M P x y
  cuts : ∀ j x y, le j a → x ∈ X → y ∈ X →
    (meet R j x y ↔ ∀ n, n ∈ j → EvaluatedMatch B E n x y)

theorem hitUpDown (e : Initial i) {w C E j f g : U} {E' : V}
    (cmp : ∀ x y, row C j x → row C j y → (rel E' (i j) (i x) (i y) ↔ rel E j x y))
    (hf : RankedRoster w C j f) (hg : RankedRoster w C j g) :
    hit E' (i j) (i f) (i g) ↔ hit E j f g := by
  constructor
  · intro m k u v
    obtain ⟨l,y,q,t⟩ := m _ _ (e.valUp v)
    obtain ⟨a,b,p,rfl,rfl⟩ := e.back q
    exact ⟨a,b,p,(cmp _ _ (typed hf v).2 (typed hg p).2).mp t⟩
  · intro m k u v
    obtain ⟨a,b,p,rfl,rfl⟩ := e.back v
    obtain ⟨l,y,q,t⟩ := m _ _ p
    exact ⟨_,_,e.valUp q,(cmp _ _ (typed hf p).2 (typed hg q).2).mpr t⟩
end IU4101.Charts
