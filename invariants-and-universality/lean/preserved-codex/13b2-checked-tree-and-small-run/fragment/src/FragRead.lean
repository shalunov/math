import FragValuation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

open Read
variable {R v : V.obj}

structure Reads (V : ZFCModel.{0}) (A T f F R v : V.obj) : Prop where
  eval : Evaluation V T F R v
  literal : ∀ x, V.mem x A → V.Val F (V.app f x) (V.app v (V.app f x))
  filter : ∀ {G : Set V.obj}, Generic (first V) G → V.sUnion F ∈ G →
    ∀ x, V.mem x A → ∀ z, V.mem z (V.app v (V.app f x)) ↔
      ∃ y p, V.mem y A ∧ V.mem p A ∧ p ∈ G ∧ V.atPair x y p ∧ V.app v (V.app f y) = z

theorem Slice.reads (u : Slice V H A T f l)
    (h : FirstMaster V T (V.app f (C V)) (V.app f (pres V).carrier) p F g (V.sUnion F)) :
    ∃ R v, Reads V A T f F R v := by
  obtain ⟨R,v,e⟩ := evaluate u.d.transitive F
  refine ⟨_,_,e,fun _ m => e.val (u.d.maps.1.2 _ m).1,?_⟩
  intro G k b x m z
  rw [e.rule _ (u.d.maps.1.2 _ m).1]
  constructor
  · rintro ⟨y,⟨q,n,o⟩,r⟩
    have s := h.filter.sub _ n
    obtain ⟨a,j⟩ := u.entry.mp s
    obtain ⟨i,l,rfl⟩ := u.d.maps.2 y (stays u.d.transitive (u.d.maps.1.2 _ m).1 ⟨_,n,o⟩)
    refine ⟨i,q,l,a,(h.trace k b q s).mpr n,(u.d.graph_entry m l a).mp ?_,r⟩
    rwa [u.d.assignment j a]
  rintro ⟨i,q,l,a,n,o,r⟩
  have valid := k.valid _ n
  have s := u.entry.mpr ⟨a,valid⟩
  have pair := (u.d.graph_entry m l a).mpr o
  rw [u.d.assignment valid a] at pair
  exact ⟨_,⟨q,(h.trace k b q s).mp n,pair⟩,r⟩

theorem candidate_reading (W : Stock V) (l : List Formula) (params : List V.obj)
    (c : Count V S) (v : Valid V p) :
    ∃ k χ H A T f F g R w, Universe V k χ H ∧ Candidate W H A T f l ∧ V.sub S A ∧
      (∀ x ∈ params, V.mem x A) ∧ V.mem p A ∧ Walk V (V.app f (pres V).carrier) T p g ∧
      FirstMaster V T (V.app f (C V)) (V.app f (pres V).carrier) p F g (V.sUnion F) ∧
      Reads V A T f F R w := by
  obtain ⟨_,_,_,_,_,_,_,_,h,d,b,s,m,q,a⟩ := candidate_master W l params c v
  obtain ⟨_,_,r⟩ := d.slice.reads a
  exact ⟨_,_,_,_,_,_,_,_,_,_,h,d,b,s,m,q,a,r⟩

end IU13B2.Dyadic.Fragment
