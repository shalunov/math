import IU823Real

/-! Transfer actual graph reads and finite internal traces across a
transitive membership embedding that shares the entire internal omega.
There is no assumption of external standardness or elementarity. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU222FO.SharedNatGraph
universe u
variable {I O : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 10600000
set_option maxRecDepth 7400

structure Embed (I O : Model.{u}) where
  inc : I.obj → O.obj
  injective : ∀ {a b}, inc a = inc b → a = b
  mem_iff : ∀ a b, O.mem (inc a) (inc b) ↔ I.mem a b
  downward : ∀ a x, O.mem x (inc a) → ∃ b, inc b = x
  omega : inc I.omega = O.omega

namespace Embed
variable (e : Embed I O)

theorem empty : e.inc I.empty = O.empty := by
  apply O.ext
  intro x
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := e.downward _ _ h
    exact (I.empty_spec _ ((e.mem_iff _ _).mp h)).elim
  · intro h
    exact (O.empty_spec _ h).elim

theorem pair (a b : I.obj) : e.inc (I.pair a b) = O.pair (e.inc a) (e.inc b) := by
  apply O.ext
  intro x
  rw [O.pair_spec]
  constructor
  · intro z
    obtain ⟨y,rfl⟩ := e.downward _ _ z
    exact ((I.pair_spec _ _ _).mp ((e.mem_iff _ _).mp z)).imp (congrArg e.inc) (congrArg e.inc)
  · rintro (rfl|rfl)
    · exact (e.mem_iff _ _).mpr ((I.pair_spec _ _ _).mpr (.inl rfl))
    · exact (e.mem_iff _ _).mpr ((I.pair_spec _ _ _).mpr (.inr rfl))

theorem sUnion (a : I.obj) : e.inc (I.sUnion a) = O.sUnion (e.inc a) := by
  apply O.ext
  intro x
  rw [O.union_spec]
  constructor
  · intro q
    obtain ⟨t,rfl⟩ := e.downward _ _ q
    obtain ⟨r,ha,hb⟩ := (I.union_spec _ _).mp ((e.mem_iff _ _).mp q)
    exact ⟨e.inc r,(e.mem_iff _ _).mpr ha,(e.mem_iff _ _).mpr hb⟩
  · rintro ⟨y,a',b'⟩
    obtain ⟨r,rfl⟩ := e.downward _ _ a'
    obtain ⟨t,rfl⟩ := e.downward _ _ b'
    exact (e.mem_iff _ _).mpr ((I.union_spec _ _).mpr
      ⟨r,(e.mem_iff _ _).mp a',(e.mem_iff _ _).mp b'⟩)

theorem ordered (a b : I.obj) : e.inc (I.ordered a b) = O.ordered (e.inc a) (e.inc b) := by
  simp only [Sets.ordered,Sets.singleton,e.pair]

theorem succ (a : I.obj) : e.inc (I.succ a) = O.succ (e.inc a) := by
  simp only [Sets.succ,Sets.singleton,e.sUnion,e.pair]

theorem pairMember_iff (g x y : I.obj) :
    O.atPair (e.inc g) (e.inc x) (e.inc y) ↔ I.atPair g x y := by
  change O.mem (O.ordered (e.inc x) (e.inc y)) (e.inc g) ↔ _
  rw [← e.ordered]
  exact e.mem_iff _ _

theorem pairValue_has_preimage {g : I.obj} {x y : O.obj}
    (h : O.atPair (e.inc g) x y) : ∃ a, e.inc a = y := by
  obtain ⟨z,b⟩ := e.downward g _ h
  have q : O.mem (O.pair x y) (e.inc z) := by
    rw [b]
    exact (O.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨t,d⟩ := e.downward _ _ q
  apply e.downward t y
  rw [d]
  exact (O.pair_spec _ _ _).mpr (.inr rfl)

theorem read (g x : I.obj) : e.inc (IU823FO.read I g x) = IU823FO.read O (e.inc g) (e.inc x) := by
  change e.inc (pick I.empty (I.atPair g x)) = pick O.empty (O.atPair (e.inc g) (e.inc x))
  rcases (pick_iff I.empty (I.atPair g x) _).mp rfl with ⟨v,u⟩|⟨z,n⟩
  · apply (pick_iff O.empty _ _).mpr
    refine .inl ⟨(e.pairMember_iff _ _ _).mpr v,fun y c => ?_⟩
    obtain ⟨q,rfl⟩ := e.pairValue_has_preimage c
    exact congrArg e.inc (u _ ((e.pairMember_iff _ _ _).mp c))
  · apply (pick_iff O.empty _ _).mpr
    refine .inr ⟨(congrArg e.inc z).trans e.empty,?_⟩
    rintro ⟨y,hy,uy⟩
    obtain ⟨q,rfl⟩ := e.pairValue_has_preimage hy
    exact n ⟨q,(e.pairMember_iff _ _ _).mp hy,fun v hv =>
      e.injective (uy _ ((e.pairMember_iff _ _ _).mpr hv))⟩

def nat (i : N I) : N O :=
  ⟨e.inc i.v,by rw [← e.omega]; exact (e.mem_iff _ _).mpr i.ok⟩

theorem nat_injective {i j : N I} (h : e.nat i = e.nat j) : i = j :=
  N.ext (e.injective (congrArg N.v h))

theorem nat_onto (i : N O) : ∃ j, e.nat j = i := by
  have m : O.mem i.v (e.inc I.omega) := by rw [e.omega]; exact i.ok
  obtain ⟨x,r⟩ := e.downward _ _ m
  have hx := (e.mem_iff x I.omega).mp (r.symm ▸ m)
  exact ⟨⟨x,hx⟩,N.ext r⟩

theorem nat_lt_iff (i j : N I) : e.nat i < e.nat j ↔ i < j := e.mem_iff _ _

theorem nat_zero : e.nat 0 = 0 := N.ext e.empty

theorem nat_succ (i : N I) : e.nat (S i) = S (e.nat i) := N.ext (e.succ _)

theorem nat_one : e.nat 1 = 1 := by change e.nat (S 0) = S 0; rw [e.nat_succ,e.nat_zero]

theorem nat_asN (x : I.obj) : e.nat (asN I x) = asN O (e.inc x) := by
  by_cases h : I.mem x I.omega
  · let i : N I := ⟨x,h⟩
    have a : asN I x = i := asN_v i
    have b : asN O (e.inc x) = e.nat i := asN_v (e.nat i)
    exact (congrArg e.nat a).trans b.symm
  · have v : ¬O.mem (e.inc x) O.omega := by
      rw [← e.omega,e.mem_iff]; exact h
    simp only [asN,dite_eq_right h,dite_eq_right v,e.nat_zero]

theorem nat_val (g : I.obj) (i : N I) : e.nat (IU823FO.val I g i) =
    IU823FO.val O (e.inc g) (e.nat i) := by
  change e.nat (asN I (IU823FO.read I g i.v)) = asN O (IU823FO.read O (e.inc g) (e.inc i.v))
  rw [e.nat_asN,e.read]

theorem trace {b n : N I} {s : N I → N I → N I}
    {t : N O → N O → N O} {g : I.obj} (h : Trace b s n g)
    (align : ∀ i j, e.nat (s i j) = t (e.nat i) (e.nat j)) :
    Trace (e.nat b) t (e.nat n) (e.inc g) := by
  refine ⟨?_,?_⟩
  · rw [← e.nat_zero,← e.nat_val,h.1]
  · intro j hj
    obtain ⟨i,rfl⟩ := e.nat_onto j
    rw [← e.nat_succ,← e.nat_val,← e.nat_val,h.2 i ((e.nat_lt_iff _ _).mp hj),align]

theorem nat_iter (b n : N I) {s : N I → N I → N I} {t : N O → N O → N O}
    (ds : Step s) (align : ∀ i j, e.nat (s i j) = t (e.nat i) (e.nat j)) :
    e.nat (iter b s n) = iter (e.nat b) t (e.nat n) := by
  obtain ⟨f,h⟩ := trace_exists b ds n
  exact (congrArg e.nat h.unique).trans ((e.nat_val f n).trans (e.trace h align).unique.symm)

def real (r : Real I) : Real O := ⟨e.inc r.v,fun x hx => by
  obtain ⟨y,rfl⟩ := e.downward _ _ hx
  rw [← e.omega,e.mem_iff]
  exact r.sub _ ((e.mem_iff _ _).mp hx)⟩

theorem real_bit (r : Real I) (i : N I) :
    e.nat (bit r i) = bit (e.real r) (e.nat i) := by
  change e.nat (if I.mem i.v r.v then 1 else 0) =
    (if O.mem (e.inc i.v) (e.inc r.v) then 1 else 0)
  rw [e.mem_iff]
  by_cases h : I.mem i.v r.v <;> simp [h,e.nat_one,e.nat_zero]

end Embed
end IU222FO.SharedNatGraph
