import IU4102PhysicalWordBank
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

structure IncreasingLadder (w t f : V) : Prop where
  maps : maps f w t
  strictly : ∀ n m x y, val f n x → val f m y → n ∈ m → x ∈ y
  cofinal : ∀ x, x ∈ t → ∃ n y, val f n y ∧ x ∈ y

def OutOf (t f n : V) : Prop := ∃ y, val f n y ∧ y ∉ t

def outOfF (t f n : Nat) : F :=
  ex (both (valF (f+1) (n+1) 0) (.imp (.mem 0 (t+1)) .bot))

theorem outOfS (s : Nat → V) (t f n : Nat) :
    sat (outOfF t f n) s ↔ OutOf (s t) (s f) (s n) := by
  simp only [outOfF,OutOf,exS,andS,valS,sat,push,Not]

/-- In a different limit, the trace of a strictly increasing omega-ladder
on the new limit is bounded. If the earlier-built ladder converges above
the new limit, use its first exit; this is internal, including ω of any model. -/
theorem ladderTraceBounded (H : ZF V) {w s t f : V} (hw : omega w)
    (os : ord s) (ot : ord t) (lt : ¬ void t) (ne : s ≠ t)
    (hf : IncreasingLadder w s f) :
    ∃ b, b ∈ t ∧ ∀ n y, val f n y → y ∈ t → le y b := by
  have ow := omegaOrd H hw
  rcases compareOrd H os ot with (st|st)|ts
  · exact ⟨s,st,fun n y ny _ => .inl (typed hf.maps ny).2⟩
  · exact (ne st).elim
  obtain ⟨n,y,ny,ty⟩ := hf.cofinal t ts
  obtain ⟨m,hm⟩ := firstExists H ow (OutOf t f) (outOfF 1 2 0) (push t fun _ => f)
    (by intro; simp only [outOfS,push])
    ⟨n,(typed hf.maps ny).1,y,ny,(fun yt => asymm H ty yt)⟩
  obtain ⟨v,mv,vt⟩ := hm.2.1
  have prior (k u : V) (ku : val f k u) (ut : u ∈ t) : k ∈ m := by
    rcases comparable H ow (typed hf.maps ku).1 hm.1 with (km|km)|mk
    · exact km
    · subst k
      exact (vt ((unique hf.maps ku mv) ▸ ut)).elim
    · exact (vt (ot.1 u ut v (hf.strictly m k v u mv ku mk))).elim
  rcases natCases H hw m hm.1 with z|⟨k,kw,sk⟩
  · obtain ⟨base,bt⟩ : ∃ b : V, b ∈ t := Classical.byContradiction
      (fun h => lt (fun z' hz => h ⟨z',hz⟩))
    exact ⟨base,bt,fun n' y' n'y yt' => (z n' (prior n' y' n'y yt')).elim⟩
  · obtain ⟨b,kb⟩ := total hf.maps kw
    have bt : b ∈ t := Classical.byContradiction fun h =>
      hm.2.2 k ((sk k).mpr (.inr rfl)) ⟨b,kb,h⟩
    refine ⟨b,bt,?_⟩
    intro p y' py yt'
    rcases (sk p).mp (prior p y' py yt') with h|h
    · exact .inl (hf.strictly p k y' b py kb h)
    · subst p
      exact .inr (unique hf.maps py kb)

def StoredLadder (R k t f : V) : Prop := ∃ z, val R k z ∧ pair z t f

def storedLadderF (R k t f : Nat) : F :=
  ex (both (valF (R+1) (k+1) 0) (pairF 0 (t+1) (f+1)))

theorem storedLadderS (s : Nat → V) (R k t f : Nat) :
    sat (storedLadderF R k t f) s ↔ StoredLadder (s R) (s k) (s t) (s f) := by
  simp only [storedLadderF,StoredLadder,exS,andS,valS,pairS,push]

def BoundedTrace (t R n b : V) : Prop :=
  b ∈ t ∧ ∀ k s f m y, k ∈ n → StoredLadder R k s f → val f m y → y ∈ t → le y b

def boundedTraceF (t R n b : Nat) : F :=
  both (.mem b t) <| .all <| .all <| .all <| .all <| .all <| .imp (.mem 4 (n+5)) <|
    .imp (storedLadderF (R+5) 4 3 2) <| .imp (valF 2 1 0) <|
      .imp (.mem 0 (t+5)) (alt (.mem 0 (b+5)) (.eq 0 (b+5)))

theorem boundedTraceS (s : Nat → V) (t R n b : Nat) :
    sat (boundedTraceF t R n b) s ↔ BoundedTrace (s t) (s R) (s n) (s b) := by
  simp only [boundedTraceF,BoundedTrace,andS,sat,storedLadderS,valS,orS,push,le]

/-- Finitely many earlier allocated ladders cannot exhaust any later
limit: their combined trace in that limit is bounded internally. -/
theorem finiteLadderTracesBounded (H : ZF V) {w t R n : V}
    (hw : omega w) (ot : ord t) (lt : ¬ void t) (nw : n ∈ w)
    (hR : fam R (el n))
    (old : ∀ k s f, k ∈ n → StoredLadder R k s f → ord s ∧ s ≠ t ∧ IncreasingLadder w s f) :
    ∃ b, BoundedTrace t R n b := by
  obtain ⟨base,bt⟩ : ∃ b : V, b ∈ t := Classical.byContradiction
    (fun h => lt (fun z hz => h ⟨z,hz⟩))
  have pp : ∀ k, k ∈ w → le k n → ∃ b, BoundedTrace t R k b := by
    refine stepInduction H hw (fun k => le k n → ∃ b, BoundedTrace t R k b)
      (.imp (alt (.mem 0 1) (.eq 0 1)) (ex (boundedTraceF 3 4 1 0)))
      (push n (push t fun _ => R))
      (by intros; simp only [le,sat,orS,exS,boundedTraceS,push])
      (fun k _ v _ => ⟨base,bt,fun m _ _ _ _ mk => (v m mk).elim⟩) ?_
    intro k k' _ _ s prev k'n
    have kk' := (s k).mpr (.inr rfl)
    have kn : k ∈ n := subOfLe (ordMember (omegaOrd H hw) nw) k'n k kk'
    obtain ⟨b,hb⟩ := prev (.inl kn)
    by_cases has : ∃ s f, StoredLadder R k s f
    · obtain ⟨s0,f0,h0⟩ := has
      obtain ⟨os,ne,gs⟩ := old k s0 f0 kn h0
      obtain ⟨b',bb⟩ := ladderTraceBounded H hw os ot lt ne gs
      have top : ∃ c, c ∈ t ∧ le b c ∧ le b' c := by
        rcases comparable H ot hb.1 bb.1 with h|h
        · exact ⟨b',bb.1,h,.inr rfl⟩
        · exact ⟨b,hb.1,.inr rfl,.inl h⟩
      obtain ⟨c,ct,bc,b'c⟩ := top
      refine ⟨c,ct,?_⟩
      intro m s' f' j y mk m' jy yt
      rcases (s m).mp mk with mk|mk
      · exact leTrans (ordMember ot ct) (hb.2 m s' f' j y mk m' jy yt) bc
      · subst m
        obtain ⟨x,kx,hx⟩ := m'
        obtain ⟨u,ku,hu⟩ := h0
        obtain ⟨e,e'⟩ := pairInj hx ((unique hR ku kx) ▸ hu)
        subst f'
        exact leTrans (ordMember ot ct) (bb.2 j y jy yt) b'c
    · refine ⟨b,hb.1,?_⟩
      intro m s' f' j y mk m' jy yt
      rcases (s m).mp mk with mk|mk
      · exact hb.2 m s' f' j y mk m' jy yt
      · exact (has ⟨s',f',mk ▸ m'⟩).elim
  exact pp n nw (.inr rfl)

end IU4102.Native
