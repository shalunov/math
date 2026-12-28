import NativeStamp1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {G : Set V.obj} {o F x j y : V.obj}

theorem zero_two (V : ZFCModel.{0}) : V.mem V.empty V.omegaTwo :=
  inf_sub (inf_two V) _ V.laws.infinity.1.1

theorem occupied (g : Generic (block v) G) (hi : V.mem i v.c) :
    ∃ p ∈ G, V.mem i (π₀ V (π₁ V p)) := by
  obtain ⟨_,_,s⟩ := slots V
  obtain ⟨_,_,_,_,p,hp,a⟩ := stamp_high g hi (s _ (zero_two V)) (zero_two V)
  exact ⟨p,hp,((row_data (omegaInf V) V.laws.omegaOne_spec (unpack (g.valid _ hp)).2.1).keys a).1⟩

theorem intersection (g : Generic (block v) G) (hi : V.mem i v.c) (hj : V.mem j v.c)
    (ne : i ≠ j) :
    ∃ Z, V.AtMost Z V.omega ∧
      ∀ z, V.mem z V.omegaTwo → Occurs V G i z → Occurs V G j z → V.mem z Z := by
  obtain ⟨p,hp,a⟩ := occupied g hi
  obtain ⟨q,hq,b⟩ := occupied g hj
  obtain ⟨t,ht,l,r⟩ := g.directed _ hp _ hq
  have m := row_data (omegaInf V) V.laws.omegaOne_spec (unpack (g.valid _ ht)).2.1
  obtain ⟨Z,w,n⟩ := image_sub (fieldDF V true) _ V.omegaTwo (by
    intro x hx
    obtain ⟨_,_,_,e,rfl⟩ := m.edge _ hx
    change V.mem (π₁ V _) _
    rwa [π₁_pair])
  refine ⟨Z,IU16410.ZFCModel.trans n m.size,?_⟩
  rintro z hz ⟨u,hu,iu⟩ ⟨a',ha,ja⟩
  obtain ⟨_,hc,cu,ca⟩ := g.directed _ hu _ ha
  obtain ⟨_,_,dc,dt⟩ := g.directed _ hc _ ht
  have ij := ((row_le (projection dt).2).2.2 _ _ ((row_le (projection l).2).1 _ a)
    ((row_le (projection r).2).1 _ b) ne z hz).mp
      ⟨(row_le (projection (dc.trans cu)).2).2.1 _ iu,(row_le (projection (dc.trans ca)).2).2.1 _ ja⟩
  exact (w _).mpr ⟨_,ij.1,π₁_pair _ _ _⟩

theorem bound_inc {P : Poset V} (c : Coded V P) (g : Generic P G) (h : o ∈ G)
    (l : V.AtMost A B) : (carrier c g o).AtMost (inc g o A) (inc g o B) := by
  obtain ⟨f,m,j⟩ := l
  obtain ⟨a,t⟩ := inc_map c g h m
  refine ⟨_,a,?_⟩
  intro x y hx hy eq
  obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
  obtain ⟨j',hj,rfl⟩ := (inc_members g h _ _).mp hy
  rw [t i hi,t j' hj] at eq
  exact congrArg _ (j _ _ hi hj (inc_injective c g h eq))

theorem generic_band (g : Generic (block v) G) (h : o ∈ G)
    (z : (carrier D.ground_codes.locks g o).ZFC) :
    let E := model _ _ _ z
    ∃ R, (∀ i x, E.atPair R i x → E.mem i (inc g o v.c) ∧ E.mem x E.omegaTwo) ∧
      ∀ i x, V.mem i v.c → V.mem x V.omegaTwo →
        (E.atPair R (inc g o i) (inc g o x) ↔ Occurs V G i x) := by
  let c := D.ground_codes.locks
  let E := model c g o z
  obtain ⟨H,u,_,_⟩ := (world c g h).interpretation
  obtain ⟨R,s⟩ := E.defineRel (inc g o v.c) E.omegaTwo
    (fun i x => ∃ p, E.mem p (g.name H) ∧ E.atPair (band E p) i x) (by
      apply DP.some
      apply DP.both
      · slots1634
      exact DP.atPair (fieldDF E true (fieldDF E true (DF.here _)))
        (DF.here _).up.up (DF.here _).up)
  refine ⟨R,?_,?_⟩
  · intro i x t
    obtain ⟨_,_,a,b,e⟩ := s.1 _ t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=E) e
    exact ⟨a,b⟩
  intro i x hi hx
  have tr (p) (hp : p ∈ G) : band E (inc g o p) = inc g o (band V p) := by
    have a := unpack (g.valid _ hp)
    have e := a.2.2.1.trans (congrArg _ (row_eq a.2.1))
    have j (x y) : inc g o (V.ordered x y) = E.ordered (inc g o x) (inc g o y) :=
      inc_ordered c g h x y
    rw [e]
    simp only [band,j,π₁_pair]
    erw [π₁_pair E,π₁_pair E]
  refine (s.2 (inc g o i) (inc g o x) ((inc_mem c g h _ _).mpr hi)
    ((inc_mem c g h _ _).mpr hx)).trans ?_
  constructor
  · rintro ⟨q,hq,t⟩
    obtain ⟨p,hp,rfl⟩ := (u g _).mp hq
    rw [tr p hp] at t
    exact ⟨p,hp,(inc_entry c g h _ _ _).mp t⟩
  · rintro ⟨p,hp,t⟩
    exact ⟨_,(u g _).mpr ⟨p,hp,rfl⟩,by rw [tr p hp]; exact (inc_entry c g h _ _ _).mpr t⟩
end Lock
end
end IU1634.Native
