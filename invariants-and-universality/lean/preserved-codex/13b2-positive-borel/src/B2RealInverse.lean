import B2BandInverse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

theorem orderGraph_preimage (h : lineModel V X b Y) (u : V.Product Y Y H)
    (m : V.Map F Y Y) (z : borelOn V H (orderPlaneOpen V Y H) F)
    (a : borelOn V Y (orderLineOpen V Y) A) (r : Pulls V Y F A B) :
    borelOn V Y (orderLineOpen V Y) B := by
  have j := (pulls_iff m).mp r
  refine ⟨fun _ i => ((j _).mp i).1,?_⟩
  intro S s o
  have zero : V.mem V.empty S :=
    o _ ⟨fun _ e => (V.laws.empty_spec _ e).elim,fun _ e => (V.laws.empty_spec _ e).elim⟩
  obtain ⟨_,l⟩ := V.relate V.omega S
    (push V.omega (push V.empty (push (C V) (push b (push Y (V.env B))))))
    (fun q => ∀ x, V.mem x (q 1) ↔ V.mem x (q 7) ∧
       inLineBand V (q 2) (q 3) (q 4) (q 5) (q 6) (q 0) x)
    (by unfold inLineBand mixedAt MatchesWord; int16410)
  change V.Rel V.omega S _ (fun i D => ∀ x, V.mem x D ↔
    V.mem x B ∧ inLineBand V V.omega V.empty (C V) b Y i x) at l
  obtain ⟨w,p,q⟩ := select l (fun i e => by
    obtain ⟨U,d⟩ := isBand.exists V b Y i
    have lo := d.isOpen h e
    by_cases v : ∃ x, V.mem x U
    · obtain ⟨_,c⟩ := v
      obtain ⟨_,f⟩ := bandClamp.make h d e c
      obtain ⟨D,n,g⟩ := orderGraph_band h u m z a f lo ⟨s,zero⟩ o
      obtain ⟨T,t⟩ := V.cut D (V.env U) (fun t => V.mem (t 0) (t 1)) (by int16410)
      change ∀ x, V.mem x T ↔ V.mem x D ∧ V.mem x U at t
      refine ⟨T,s.meet _ _ _ n (o _ (h.opens.mp lo)) t,?_⟩
      intro x
      rw [t,←d x,j]
      exact and_congr_left fun y => (g x y).trans (and_iff_right (lo.1 x y)).symm
    exact ⟨_,zero,fun x => iff_of_false (V.laws.empty_spec _) (fun y => v ⟨x,(d x).mpr y.2⟩)⟩)
  apply s.gather _ _ p
  intro x
  constructor
  · intro i
    obtain ⟨n,e,t⟩ := h.cover ((j _).mp i).1
    exact ⟨n,e,(q n e x).mpr ⟨i,t n (fun _ m => m)⟩⟩
  rintro ⟨n,e,v⟩
  exact ((q _ e x).mp v).1

theorem orderGraph_map (h : lineModel V X b Y) (u : V.Product Y Y H)
    (m : V.Map F Y Y) (z : borelOn V H (orderPlaneOpen V Y H) F) : orderBorelMap V Y F := by
  refine ⟨m,?_⟩
  intro A a
  obtain ⟨B,r⟩ := inverse V Y F A
  exact ⟨B,orderGraph_preimage h u m z a r,fun _ i => ((pulls_iff m).mp r _).trans (and_iff_right i)⟩

end IU13B2.Dyadic.InternalTree.Loom
