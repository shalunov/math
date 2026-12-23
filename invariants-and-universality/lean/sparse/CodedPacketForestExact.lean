module
public import BlockIncidenceUnfold

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.PacketRay
noncomputable section

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Children of a proposed ray node omit its one known incoming neighbor.
The root packet has no incoming neighbor. -/
def child (G : SimpleGraph V) (x : V) (prev : Option V) (y : V) : Prop :=
  G.Adj x y ∧ some y ≠ prev

def LeafSlots (G : SimpleGraph V) (x : V) (prev : Option V) :=
  {y : V // child G x prev y ∧ valency G y = 1}

def leafCount (b : Bool) : ℕ := if b then 3 else 2

/-- These are tests on the actual receiver star. The middle alternative
(degree exactly countably infinite) is deliberately not a legal marker. -/
structure Marker (G : SimpleGraph V) (x : V) (prev : Option V) where
  next : V
  bit : Bool
  exit : Option V
  finite_here : valency G x < ℵ₀
  next_child : child G x prev next
  next_degree : 1 < valency G next ∧ valency G next < ℵ₀
  next_unique : ∀ y, child G x prev y → 1 < valency G y → valency G y < ℵ₀ → y = next
  exit_read : ∀ y, exit = some y ↔ child G x prev y ∧ ℵ₀ < valency G y
  leaves_read : Cardinal.mk (LeafSlots G x prev) = leafCount bit
  no_junk : ∀ y, child G x prev y → y = next ∨ valency G y = 1 ∨ ℵ₀ < valency G y

theorem marker_unique {x : V} {prev : Option V} (m n : Marker G x prev) :
    m.next = n.next ∧ m.bit = n.bit ∧ m.exit = n.exit := by
  refine ⟨n.next_unique _ m.next_child m.next_degree.1 m.next_degree.2,?_,
    Option.ext fun y => (m.exit_read y).trans (n.exit_read y).symm⟩
  have hb := (m.leaves_read.symm.trans n.leaves_read)
  have h := Nat.cast_inj.mp hb
  have hi : Function.Injective leafCount := by decide
  exact hi h

theorem finite_children_onto (f : G →g H) (hf : Function.Injective f)
    (hv : PreservesValency G H f) {x : V} {prev : Option V}
    (hFinite : valency G x < ℵ₀) (y : W) :
    child H (f x) (prev.map f) y ↔ ∃ z, child G x prev z ∧ f z = y := by
  constructor
  · intro hy
    let _ : Finite (G.neighborSet x) := Cardinal.lt_aleph0_iff_finite.mp hFinite
    have hh : y ∈ f '' G.neighborSet x := (fillsStar_of_finite G H f hf hv x).symm ▸ hy.1
    obtain ⟨z,hz,rfl⟩ := hh
    exact ⟨z,⟨hz,fun he => hy.2 (congrArg (Option.map f) he)⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨f.map_adj hz.1,fun he => hz.2 (Option.map_injective hf he)⟩

def finite_leaf_equiv (f : G →g H) (hf : Function.Injective f)
    (hv : PreservesValency G H f) {x : V} {prev : Option V}
    (hFinite : valency G x < ℵ₀) :
    LeafSlots G x prev ≃ LeafSlots H (f x) (prev.map f) :=
  Equiv.ofBijective (fun z =>
    ⟨f z.val, (finite_children_onto f hf hv hFinite _).mpr ⟨z.val,z.property.1,rfl⟩,
      (hv z.val).symm.trans z.property.2⟩) ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)),by
        rintro ⟨y,hy,h1⟩
        obtain ⟨x,hx,rfl⟩ := (finite_children_onto f hf hv hFinite y).mp hy
        exact ⟨⟨x,hx,(hv x).trans h1⟩,rfl⟩⟩

/-- Finite exhaustivity makes the local decoder absolute under every weak
valency embedding, even into an arbitrary graph. Exit degrees remain
ambient and no assumption about inducedness is needed. -/
def Marker.map {x : V} {prev : Option V} (m : Marker G x prev)
    (f : G →g H) (hf : Function.Injective f) (hv : PreservesValency G H f) :
    Marker H (f x) (prev.map f) where
  next := f m.next
  bit := m.bit
  exit := m.exit.map f
  finite_here := (hv x).symm.trans_lt m.finite_here
  next_child := (finite_children_onto f hf hv m.finite_here _).mpr
    ⟨m.next,m.next_child,rfl⟩
  next_degree := ⟨m.next_degree.1.trans_eq (hv m.next), (hv m.next).symm.trans_lt m.next_degree.2⟩
  next_unique := by
    intro y hy hd hd'
    obtain ⟨z,hz,rfl⟩ := (finite_children_onto f hf hv m.finite_here y).mp hy
    exact congrArg f (m.next_unique z hz (hd.trans_eq (hv z).symm) ((hv z).trans_lt hd'))
  exit_read := by
    intro y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
      exact ⟨(finite_children_onto f hf hv m.finite_here _).mpr
        ⟨z,((m.exit_read z).mp hz).1,rfl⟩,
        ((m.exit_read z).mp hz).2.trans_eq (hv z)⟩
    · rintro ⟨hy,hd⟩
      obtain ⟨z,hz,rfl⟩ := (finite_children_onto f hf hv m.finite_here y).mp hy
      exact Option.map_eq_some_iff.mpr ⟨z,(m.exit_read z).mpr ⟨hz,hd.trans_eq (hv z).symm⟩,rfl⟩
  leaves_read :=
    (Cardinal.mk_congr (finite_leaf_equiv f hf hv m.finite_here)).symm.trans m.leaves_read
  no_junk := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (finite_children_onto f hf hv m.finite_here y).mp hy
    rcases m.no_junk z hz with h|h|h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (Or.inl ((hv z).symm.trans h))
    · exact Or.inr (Or.inr (h.trans_eq (hv z)))

def previous {V : Type u} (p : ℕ → V) (startParent : Option V) : ℕ → Option V
  | 0 => startParent
  | n+1 => some (p n)

structure RayReadout (G : SimpleGraph V) (root : V) (parent : Option V) where
  point : ℕ → V
  begins : point 0 = root
  marker : ∀ n, Marker G (point n) (previous point parent n)
  next_eq : ∀ n, (marker n).next = point (n+1)
  injective : Function.Injective point

def RayReadout.bits {x : V} {parent : Option V} (R : RayReadout G x parent) : ℕ → Bool :=
  fun n => (R.marker n).bit

def RayReadout.exits {x : V} {parent : Option V} (R : RayReadout G x parent) : ℕ → Option V :=
  fun n => (R.marker n).exit

def Marker.reindex {x y : V} {p q : Option V} (m : Marker G x p) (hx : x = y)
    (hp : p = q) : Marker G y q := hx ▸ hp ▸ m

theorem Marker.reindex_exact {x y : V} {p q : Option V} (m : Marker G x p) (hx : x = y)
    (hp : p = q) :
    (m.reindex hx hp).next = m.next ∧ (m.reindex hx hp).bit = m.bit ∧
      (m.reindex hx hp).exit = m.exit := by
  subst y
  subst q
  exact ⟨rfl,rfl,rfl⟩

theorem previous_map (p : ℕ → V) (prev : Option V) (f : V → W)
    (n : ℕ) : (previous p prev n).map f = previous (fun n => f (p n)) (prev.map f) n := by
  cases n <;> rfl

def RayReadout.map {x : V} {prev : Option V} (R : RayReadout G x prev)
    (f : G →g H) (hf : Function.Injective f) (hv : PreservesValency G H f) :
    RayReadout H (f x) (prev.map f) where
  point n := f (R.point n)
  begins := congrArg f R.begins
  marker n := ((R.marker n).map f hf hv).reindex rfl (previous_map R.point prev f n)
  next_eq n := (((R.marker n).map f hf hv).reindex_exact rfl (previous_map R.point prev f n)).1.trans
    (congrArg f (R.next_eq n))
  injective := hf.comp R.injective

theorem RayReadout.map_exact {x : V} {prev : Option V} (R : RayReadout G x prev)
    (f : G →g H) (hf : Function.Injective f) (hv : PreservesValency G H f) (n : ℕ) :
    (R.map f hf hv).bits n = R.bits n ∧ (R.map f hf hv).exits n = (R.exits n).map f :=
  (((R.marker n).map f hf hv).reindex_exact rfl (previous_map R.point prev f n)).2

theorem RayReadout.unique {x : V} {parent : Option V}
    (A B : RayReadout G x parent) :
    A.point = B.point ∧ A.bits = B.bits ∧ A.exits = B.exits := by
  have he (n : ℕ) : A.point n = B.point n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact A.begins.trans B.begins.symm
      | succ k =>
        have hPoint : A.point k = B.point k := ih k (Nat.lt_succ_self _)
        have hPrev : previous A.point parent k = previous B.point parent k := by
          cases k with
          | zero => rfl
          | succ j => exact congrArg some (ih j (Nat.lt_succ_of_lt (Nat.lt_succ_self _)))
        let B' : Marker G (A.point k) (previous A.point parent k) :=
          (B.marker k).reindex hPoint.symm hPrev.symm
        have hn : B'.next = B.point (k+1) :=
          ((B.marker k).reindex_exact hPoint.symm hPrev.symm).1.trans (B.next_eq k)
        exact (A.next_eq k).symm.trans ((marker_unique (A.marker k) B').1.trans hn)
  have hPoints : A.point = B.point := funext he
  cases A with
  | mk a ha am an ai =>
    cases B with
    | mk b hb bm bn bi =>
      change a = b at hPoints
      subst b
      refine ⟨rfl,funext ?_,funext ?_⟩
      · exact fun n => (marker_unique (am n) (bm n)).2.1
      · exact fun n => (marker_unique (am n) (bm n)).2.2

#print axioms marker_unique
#print axioms finite_children_onto
#print axioms Marker.map
#print axioms RayReadout.map_exact
#print axioms RayReadout.unique

end
end IU.Root.BlockIncidence.PacketRay

@[expose] public section
open scoped Cardinal
open SimpleGraph
namespace IU.Root.BlockIncidence.PacketDictionary
noncomputable section

/-- A numbered countable packet. Every point, block, and exit position is
named by a natural number, including the optional external parent slot. -/
structure Packet where
  points : Set ℕ
  blocks : Set ℕ
  membership : Set (ℕ × ℕ)
  adjacency : Set (ℕ × ℕ × ℕ)
  incoming : Option ℕ
  numberedExit : Set (ℕ × ℕ)

inductive PacketTest
  | point : ℕ → PacketTest
  | block : ℕ → PacketTest
  | mem : ℕ → ℕ → PacketTest
  | edge : ℕ → ℕ → ℕ → PacketTest
  | previous : ℕ → PacketTest
  | exit : ℕ → ℕ → PacketTest

/-- A fixed arithmetic indexing of all tests, independent of the packet. -/
def testIndex : PacketTest ↪ ℕ where
  toFun
    | .point n => 6*n
    | .block n => 6*n+1
    | .mem n m => 6*(Nat.pair n m)+2
    | .edge b x y => 6*(Nat.pair b (Nat.pair x y))+3
    | .previous n => 6*n+4
    | .exit n m => 6*(Nat.pair n m)+5
  inj' := by
    intro x y h
    have hmod := congrArg (· % 6) h
    cases x <;> cases y
    all_goals
      simp only [Nat.mul_mod_right, Nat.add_mod, Nat.mod_mod, Nat.zero_add] at hmod
      try omega
    all_goals simp only at h
    · congr 1
      omega
    · congr 1
      omega
    · rename_i a b c d
      have he : Nat.pair a b = Nat.pair c d := by omega
      simp only [Nat.pair_eq_pair] at he
      obtain ⟨rfl,rfl⟩ := he
      rfl
    · rename_i a b c d e f
      have he : Nat.pair a (Nat.pair b c) = Nat.pair d (Nat.pair e f) := by omega
      simp only [Nat.pair_eq_pair] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      rfl
    · congr 1
      omega
    · rename_i a b c d
      have he : Nat.pair a b = Nat.pair c d := by omega
      simp only [Nat.pair_eq_pair] at he
      obtain ⟨rfl,rfl⟩ := he
      rfl

def Packet.holds (P : Packet) : PacketTest → Prop
  | .point n => n ∈ P.points
  | .block n => n ∈ P.blocks
  | .mem i x => (i,x) ∈ P.membership
  | .edge i x y => (i,x,y) ∈ P.adjacency
  | .previous x => P.incoming = some x
  | .exit n x => (n,x) ∈ P.numberedExit

def Packet.bits (P : Packet) (n : ℕ) : Bool := by
  classical
  exact decide (∃ t, testIndex t = n ∧ P.holds t)

theorem packet_bits_exact (P : Packet) (t : PacketTest) :
    P.bits (testIndex t) = true ↔ P.holds t := by
  classical
  unfold Packet.bits
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨x,hx,hP⟩ => testIndex.injective hx ▸ hP,fun h => ⟨t,rfl,h⟩⟩

theorem eq_of_same_tests {P Q : Packet} (h : ∀ t, P.holds t ↔ Q.holds t) : P = Q := by
  cases P with
  | mk pp pb pm pa pi pe =>
    cases Q with
    | mk qp qb qm qa qi qe =>
      have hp : pp = qp := Set.ext fun n => h (.point n)
      have hb : pb = qb := Set.ext fun n => h (.block n)
      have hm : pm = qm := Set.ext (by rintro ⟨i,x⟩; exact h (.mem i x))
      have ha : pa = qa := Set.ext (by rintro ⟨i,x,y⟩; exact h (.edge i x y))
      have hi : pi = qi := Option.ext fun x => h (.previous x)
      have he : pe = qe := Set.ext (by rintro ⟨i,x⟩; exact h (.exit i x))
      cases hp
      cases hb
      cases hm
      cases ha
      cases hi
      cases he
      rfl

def packetReal : Packet ↪ (ℕ → Bool) :=
  ⟨Packet.bits,fun P Q h => eq_of_same_tests fun t =>
    (packet_bits_exact P t).symm.trans
      (Iff.of_eq (congrArg (fun p : ℕ → Bool => p (testIndex t) = true) h)) |>.trans
        (packet_bits_exact Q t)⟩

variable {V B : Type u} (S : System V B)
variable (point : V ↪ ℕ) (tag : B ↪ ℕ)

/-- The tests retain actual incidences and actual adjacencies separately.
This also permits nonincidence edges to be rejected before assembly. -/
def namePacket (incoming : Option V) (exits : Set (ℕ × V)) : Packet where
  points := Set.range point
  blocks := Set.range tag
  membership := {p | ∃ b x, p = (tag b,point x) ∧ x ∈ S.members b}
  adjacency := {p | ∃ b x y, p = (tag b,point x,point y) ∧ (S.piece b).Adj x y}
  incoming := incoming.map point
  numberedExit := {p | ∃ x, p.2 = point x ∧ (p.1,x) ∈ exits}

theorem named_incidence (incoming : Option V) (exits : Set (ℕ × V)) (b : B) (x : V) :
    (tag b,point x) ∈ (namePacket S point tag incoming exits).membership ↔ x ∈ S.members b := by
  constructor
  · rintro ⟨d,y,h,hm⟩
    have h₁ : b = d := tag.injective (congrArg Prod.fst h)
    have h₂ : x = y := point.injective (congrArg Prod.snd h)
    subst d
    subst y
    exact hm
  · exact fun h => ⟨b,x,rfl,h⟩

theorem named_adjacency (incoming : Option V) (exits : Set (ℕ × V)) (b : B) (x y : V) :
    (tag b,point x,point y) ∈ (namePacket S point tag incoming exits).adjacency ↔
      (S.piece b).Adj x y := by
  constructor
  · rintro ⟨d,u,v,h,hm⟩
    have h₁ : b = d := tag.injective (congrArg Prod.fst h)
    have h₂ : x = u := point.injective (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h)
    have h₃ : y = v := point.injective (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h)
    subst d
    subst u
    subst v
    exact hm
  · exact fun h => ⟨b,x,y,rfl,h⟩

theorem named_incoming (incoming : Option V) (exits : Set (ℕ × V)) (x : V) :
    (namePacket S point tag incoming exits).incoming = some (point x) ↔ incoming = some x := by
  change incoming.map point = (some x).map point ↔ incoming = some x
  exact ⟨fun h => Option.map_injective point.injective h,congrArg (Option.map point)⟩

theorem named_exit (incoming : Option V) (exits : Set (ℕ × V)) (n : ℕ) (x : V) :
    (n,point x) ∈ (namePacket S point tag incoming exits).numberedExit ↔ (n,x) ∈ exits := by
  constructor
  · rintro ⟨y,he,hy⟩
    have h : x = y := point.injective he
    subst y
    exact hy
  · exact fun h => ⟨x,rfl,h⟩

theorem number_countable_packet (hV : Cardinal.mk V ≤ ℵ₀) (hB : Cardinal.mk B ≤ ℵ₀) :
    Nonempty (V ↪ ℕ) ∧ Nonempty (B ↪ ℕ) := by
  have _ : Countable V := Cardinal.mk_le_aleph0_iff.mp hV
  have _ : Countable B := Cardinal.mk_le_aleph0_iff.mp hB
  exact ⟨nonempty_embedding_nat V,nonempty_embedding_nat B⟩

#print axioms packetReal
#print axioms named_incidence
#print axioms named_adjacency
#print axioms named_incoming
#print axioms named_exit
#print axioms number_countable_packet

end
end IU.Root.BlockIncidence.PacketDictionary

@[expose] public section
open scoped Cardinal
open SimpleGraph
namespace IU.Root.BlockIncidence.PacketDecode
open PacketRay PacketDictionary

noncomputable section

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A local code is read at an actual oriented start, with the same
incoming-block flag and precisely its listed exit positions. The fixed
structural admissibility test depends on the packet, not the host. -/
structure Accepted (admissible : Packet → Prop) (G : SimpleGraph V)
    (x : V) (parent : Option V) where
  raw : RayReadout G x parent
  body : Packet
  admissible_body : admissible body
  real_eq : packetReal body = raw.bits
  incoming_eq : body.incoming.isSome = parent.isSome
  exits_eq : ∀ n, (raw.exits n).isSome = true ↔ ∃ i, (n,i) ∈ body.numberedExit

theorem Accepted.same_body_and_actual_exit {admissible : Packet → Prop} {x : V} {p : Option V}
    (a b : Accepted admissible G x p) :
    a.body = b.body ∧ a.raw.point = b.raw.point ∧ a.raw.exits = b.raw.exits := by
  obtain ⟨hp,hb,he⟩ := a.raw.unique b.raw
  exact ⟨packetReal.injective (a.real_eq.trans (hb.trans b.real_eq.symm)),hp,he⟩

def Accepted.map {admissible : Packet → Prop} {x : V} {p : Option V}
    (a : Accepted admissible G x p) (f : G →g H) (hf : Function.Injective f)
    (hv : PreservesValency G H f) :
    Accepted admissible H (f x) (p.map f) where
  raw := a.raw.map f hf hv
  body := a.body
  admissible_body := a.admissible_body
  real_eq := a.real_eq.trans (funext fun n => ((a.raw.map_exact f hf hv n).1).symm)
  incoming_eq := a.incoming_eq.trans (by cases p <;> rfl)
  exits_eq := fun n => by
    rw [(a.raw.map_exact f hf hv n).2]
    have he : ((a.raw.exits n).map f).isSome = (a.raw.exits n).isSome := by
      cases a.raw.exits n <;> rfl
    rw [he]
    exact a.exits_eq n

/-- Give an actual decoder on every graph host and every oriented start.
Invalid starts are discarded; genuine starts never depend on a choice
between different packets or an ambiguous exit. -/
def run (admissible : Packet → Prop) (G : SimpleGraph V) (x : V) (p : Option V) :
    Option (Accepted admissible G x p) := by
  classical
  exact if h : Nonempty (Accepted admissible G x p) then
    some (Classical.choice h) else none

theorem run_rejects_iff {admissible : Packet → Prop} {x : V} {p : Option V} :
    run admissible G x p = none ↔ IsEmpty (Accepted admissible G x p) := by
  classical
  unfold run
  by_cases h : Nonempty (Accepted admissible G x p)
  · rw [dite_eq_left h]
    constructor
    · intro he
      cases he
    · intro h'
      exact (h'.false h.some).elim
  · rw [dite_eq_right h]
    exact ⟨fun _ => not_nonempty_iff.mp h, fun _ => rfl⟩

/-- The receiver may choose any accepted parse. At genuine image starts,
it still reads the original packet and the actual image of each gate. -/
theorem run_exact_image {admissible : Packet → Prop} {x : V} {p : Option V}
    (a : Accepted admissible G x p) (f : G →g H) (hf : Function.Injective f)
    (hv : PreservesValency G H f) :
    ∃ b, run admissible H (f x) (p.map f) = some b ∧ b.body = a.body ∧
      (∀ n, b.raw.point n = f (a.raw.point n)) ∧
      (∀ n, b.raw.exits n = (a.raw.exits n).map f) := by
  classical
  let good := a.map f hf hv
  have h : Nonempty (Accepted admissible H (f x) (p.map f)) := ⟨good⟩
  refine ⟨Classical.choice h,?_⟩
  obtain ⟨hb,hp,he⟩ := (Classical.choice h).same_body_and_actual_exit good
  refine ⟨dite_eq_left h,hb,fun n => congrFun hp n,fun n => ?_⟩
  exact (congrFun he n).trans (a.raw.map_exact f hf hv n).2

#print axioms Accepted.same_body_and_actual_exit
#print axioms Accepted.map
#print axioms run_rejects_iff
#print axioms run_exact_image

end
end IU.Root.BlockIncidence.PacketDecode

@[expose] public section
open scoped Cardinal
open SimpleGraph
namespace IU.Root.BlockIncidence.PacketExit
noncomputable section

variable {V : Type u}

/-- Every retained start is an actual neighbor of this exit. Even when its
uncountable exit degree is singular, countably many ports per retained
start still fit in that degree. -/
theorem actual_child_packet_budget (G : SimpleGraph V) (x : V)
    (A : Set (G.neighborSet x)) (Port : A → Type u) (hPort : ∀ i, Cardinal.mk (Port i) ≤ ℵ₀)
    (hExit : ℵ₀ ≤ valency G x) :
    Cardinal.mk (Σ i, Port i) ≤ valency G x := by
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : A => valency G x) :=
      Cardinal.sum_le_sum _ _ (fun i => (hPort i).trans hExit)
    _ = Cardinal.mk A * valency G x := Cardinal.sum_const' _ _
    _ ≤ valency G x * valency G x :=
      mul_le_mul' (Cardinal.mk_subtype_le _) le_rfl
    _ = valency G x := Cardinal.mul_eq_self hExit

abbrev NewLeaf (F : V → Type u) := Σ x,F x
abbrev Padded (F : V → Type u) := V ⊕ NewLeaf F

/-- Add independent private bridge leaves at precisely the prescribed exits. -/
def pad (G : SimpleGraph V) (F : V → Type u) : SimpleGraph (Padded F) where
  Adj
    | .inl x,.inl y => G.Adj x y
    | .inl x,.inr v | .inr v,.inl x => x = v.1
    | .inr _,.inr _ => False
  symm.symm := by rintro (x|a) (y|b) h <;> first | exact h.symm | exact h
  loopless.irrefl := by rintro (x|a) h <;> first | exact h.ne rfl | exact h

def padOldIn (G : SimpleGraph V) (F : V → Type u) : G ↪g pad G F where
  toFun x := .inl x
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

def padStarEquiv (G : SimpleGraph V) (F : V → Type u) (x : V) :
    (pad G F).neighborSet (.inl x) ≃ G.neighborSet x ⊕ F x where
  toFun
    | ⟨.inl y,h⟩ => .inl ⟨y,h⟩
    | ⟨.inr ⟨j,v⟩,h⟩ => .inr (cast (congrArg F (show x = j from h).symm) v)
  invFun
    | .inl ⟨y,h⟩ => ⟨.inl y,h⟩
    | .inr v => ⟨.inr ⟨x,v⟩,rfl⟩
  left_inv := by
    rintro ⟨(y|⟨j,v⟩),h⟩
    · rfl
    · change x = j at h
      subst j
      rfl
  right_inv := by rintro (⟨y,hy⟩|v) <;> rfl

theorem pad_star_exact (G : SimpleGraph V) (F : V → Type u) (x : V) :
    valency (pad G F) (.inl x) = valency G x + Cardinal.mk (F x) := by
  change Cardinal.mk ((pad G F).neighborSet (.inl x)) = _
  rw [Cardinal.mk_congr (padStarEquiv G F x)]
  simp [Cardinal.mk_sum,valency]

theorem pad_new_degree (G : SimpleGraph V) (F : V → Type u) (f : NewLeaf F) :
    valency (pad G F) (.inr f) = 1 := by
  have e : (pad G F).neighborSet (.inr f) ≃ PUnit.{u+1} :=
    ⟨fun _ => .unit, fun _ => ⟨.inl f.1,rfl⟩,by
      rintro ⟨(x|v),h⟩
      · change x = f.1 at h
        exact Subtype.ext (congrArg Sum.inl h.symm)
      · exact h.elim, fun _ => rfl⟩
  change Cardinal.mk _ = 1
  rw [Cardinal.mk_congr e,Cardinal.mk_punit]

/-- Actual exit degrees are the desired high outgoing weight even in the
presence of a countable incoming block. No filler is added at any other
vertex; their old stars are literally unchanged up to the old inclusion. -/
theorem pad_restores_exit_weights (G : SimpleGraph V) (E : Set V) (w : V → Cardinal.{u})
    (hHigh : ∀ x ∈ E, ℵ₀ < w x) (hBudget : ∀ x ∈ E, valency G x ≤ w x) :
    ∃ (F : V → Type u),
      (∀ x ∈ E, valency (pad G F) (.inl x) = w x) ∧
      (∀ x ∉ E, FillsStar G (pad G F) (padOldIn G F) x) ∧
      (∀ f : NewLeaf F, valency (pad G F) (.inr f) = 1) := by
  classical
  let F (x : V) : Type u := if x ∈ E then (w x).out else ULift Empty
  refine ⟨F,?_,?_,pad_new_degree G F⟩
  · intro x hx
    rw [pad_star_exact,show F x = (w x).out from ite_eq_left hx,Cardinal.mk_out]
    exact Cardinal.add_eq_right (hHigh x hx).le (hBudget x hx)
  · intro x hx
    apply Set.Subset.antisymm
    · rintro _ ⟨a,ha,rfl⟩
      exact (padOldIn G F).map_adj_iff.mpr ha
    · rintro (a|⟨y,z⟩) hadj
      · exact ⟨a,hadj,rfl⟩
      · change x = y at hadj
        subst y
        have he : F x = ULift Empty := ite_eq_right hx
        exact (cast he z).down.elim

def padProjection (F : V → Type u) : Padded F → V := Sum.elim id Sigma.fst

theorem pad_adjacency_projects {G : SimpleGraph V} {F : V → Type u} {x y : Padded F}
    (h : (pad G F).Adj x y) :
    G.Adj (padProjection F x) (padProjection F y) ∨ padProjection F x = padProjection F y := by
  rcases x with (x|a) <;> rcases y with (y|b)
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (show y = a.1 from h).symm
  · exact h.elim

theorem pad_walk_shortens {G : SimpleGraph V} {F : V → Type u} {x y : Padded F}
    (w : (pad G F).Walk x y) :
    ∃ p : G.Walk (padProjection F x) (padProjection F y), p.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil,le_rfl⟩
  | cons h w ih =>
    obtain ⟨q,hq⟩ := ih
    rcases pad_adjacency_projects h with ha|he
    · exact ⟨.cons ha q, Nat.succ_le_succ hq⟩
    · exact ⟨q.copy he.symm rfl,by simpa only [Walk.length_copy,Walk.length_cons,Nat.succ_eq_add_one] using hq.trans (Nat.le_succ _)⟩

/-- Padded exit branches cannot give a shorter route between old vertices. -/
theorem pad_preservesEDist (G : SimpleGraph V) (F : V → Type u) :
    PreservesEDist G (pad G F) (padOldIn G F) := by
  intro x y
  change (pad G F).edist (.inl x) (.inl y) = G.edist x y
  apply le_antisymm
  · rw [edist_eq_sInf (G := G)]
    refine le_sInf ?_
    rintro _ ⟨p,rfl⟩
    have hp := (p.map (padOldIn G F).toHom).edist_le
    change (pad G F).edist (.inl x) (.inl y) ≤ _ at hp
    rwa [Walk.length_map] at hp
  · rw [edist_eq_sInf (G := pad G F)]
    refine le_sInf ?_
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := pad_walk_shortens p
    change G.edist x y ≤ (p.length : ℕ∞)
    exact q.edist_le.trans (by exact_mod_cast hq)

theorem pad_card_le {κ : Cardinal.{u}} (F : V → Type u) (hκ : ℵ₀ ≤ κ)
    (hV : Cardinal.mk V ≤ κ) (hF : ∀ x, Cardinal.mk (F x) ≤ κ) :
    Cardinal.mk (Padded F) ≤ κ := by
  have hN : Cardinal.mk (NewLeaf F) ≤ κ := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ _ hF).trans
      (by rw [Cardinal.sum_const']; exact ((mul_le_mul' hV le_rfl).trans_eq (Cardinal.mul_eq_self hκ)))
  simp only [Padded,Cardinal.mk_sum,Cardinal.lift_id]
  exact (add_le_add hV hN).trans_eq (Cardinal.add_eq_self hκ)

#print axioms actual_child_packet_budget
#print axioms pad_restores_exit_weights
#print axioms pad_preservesEDist
#print axioms pad_card_le

end
end IU.Root.BlockIncidence.PacketExit

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
namespace IU.Root.BlockIncidence.PacketEncode
open PacketRay PacketExit
noncomputable section

/-- A hierarchy of packet starts, with an at most countable set of gates
per packet and a concrete supply budget at every gate. -/
structure Frame (I : Type u) where
  bits : I → ℕ → Bool
  exits : I → Set ℕ
  up : I → Option (Σ i, exits i)
  depth : I → ℕ
  depth_ok : ∀ {i j} {n : exits j}, up i = some ⟨j,n⟩ →
    depth i = depth j + n.val + 2
  weight : (Σ i, exits i) → Cardinal.{u}
  weight_high : ∀ e, ℵ₀ < weight e
  enough : ∀ e, Cardinal.mk {i // up i = some e} ≤ weight e

variable {I : Type u} (F : Frame I)

abbrev Spine := I × ℕ
abbrev Gate := Σ i, F.exits i
abbrev Core := Spine (I := I) ⊕ Gate F

def stem (i : I) (n : ℕ) : Core F := .inl (i,n)
def gate (e : Gate F) : Core F := .inr e

def parent : Core F → Option (Core F)
  | .inl (i,0) => (F.up i).map (gate F)
  | .inl (i,n+1) => some (stem F i n)
  | .inr ⟨i,n⟩ => some (stem F i n.val)

def depth : Core F → ℕ
  | .inl (i,n) => F.depth i + n
  | .inr ⟨i,n⟩ => F.depth i + n.val + 1

theorem parent_depth {x y : Core F} (h : parent F y = some x) : depth F y = depth F x + 1 := by
  cases y with
  | inl p =>
    rcases p with ⟨i,(_|n)⟩
    · obtain ⟨⟨j,n⟩,hUp,hx⟩ := Option.map_eq_some_iff.mp h
      subst x
      simp only [depth,gate,Nat.add_zero]
      rw [F.depth_ok hUp]
    · have hx : stem F i n = x := Option.some.inj h
      subst x
      simp only [depth,stem]
      omega
  | inr q =>
    rcases q with ⟨i,n⟩
    have hx : stem F i n.val = x := Option.some.inj h
    subst x
    rfl

def coreGraph : SimpleGraph (Core F) where
  Adj x y := parent F y = some x ∨ parent F x = some y
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := fun x h => by
    have he := parent_depth F (h.elim id id)
    omega

theorem parent_unique {x y z : Core F}
    (hx : parent F x = some y) (hz : parent F x = some z) : y = z :=
  Option.some.inj (hx.symm.trans hz)

/-- Rank cannot turn around at a maximal vertex of a simple cycle,
because it has only one actual parent. -/
theorem core_cycleFree : CycleFree (coreGraph F) := by
  classical
  intro x p hp
  have maxFor (l : List (Core F)) (h : l ≠ []) : ∃ v ∈ l, ∀ w ∈ l, depth F w ≤ depth F v := by
    induction l with
    | nil => exact (h rfl).elim
    | cons a l ih =>
      by_cases hl : l = []
      · subst l
        exact ⟨a,by simp,by simp⟩
      · obtain ⟨v,hv,hvM⟩ := ih hl
        by_cases hA : depth F a ≤ depth F v
        · refine ⟨v,List.mem_cons_of_mem _ hv,fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl|hw
          · exact hA
          · exact hvM _ hw
        · refine ⟨a,List.mem_cons_self,fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl|hw
          · exact le_rfl
          · exact (hvM _ hw).trans (le_of_not_ge hA)
  obtain ⟨v,hv,hMax⟩ := maxFor p.support p.support_ne_nil
  let q := p.rotate v hv
  have hq := hp.rotate hv
  have hS : q.snd ∈ p.support := (mem_support_rotate_iff p v hv).mp (q.getVert_mem_support 1)
  have hT : q.penultimate ∈ p.support :=
    (mem_support_rotate_iff p v hv).mp (q.getVert_mem_support (q.length-1))
  have receive (w : Core F) (ha : (coreGraph F).Adj v w) (hw : depth F w ≤ depth F v) :
      parent F v = some w := by
    rcases ha with h|h
    · have he := parent_depth F h
      omega
    · exact h
  exact hq.snd_ne_penultimate (parent_unique F
    (receive _ (q.adj_snd hq.not_nil) (hMax _ hS))
    (receive _ (q.adj_penultimate hq.not_nil).symm (hMax _ hT)))

def fillers : Core F → Type u
  | .inl (i,n) => ULift (Fin (leafCount (F.bits i n)))
  | .inr e => (F.weight e).out

def graph : SimpleGraph (PacketExit.Padded (fillers F)) := pad (coreGraph F) (fillers F)

theorem padded_cycleFree : CycleFree (graph F) := by
  classical
  intro v p hp
  -- Every vertex on a cycle has two distinct incident neighbors; the
  -- private leaves have only one actual neighbor.
  have hRange (x : PacketExit.Padded (fillers F)) (hx : x ∈ p.support) :
      x ∈ Set.range (padOldIn (coreGraph F) (fillers F)) := by
    rcases x with (x|x)
    · exact ⟨x,rfl⟩
    · let q' := p.rotate (.inr x) hx
      have hq' : q'.IsCycle := hp.rotate hx
      have ha := q'.adj_snd hq'.not_nil
      have hb := (q'.adj_penultimate hq'.not_nil).symm
      have hAnchor {y} (h : (graph F).Adj (.inr x) y) : y = .inl x.1 := by
        rcases y with (z|z)
        · exact congrArg Sum.inl (show z = x.1 from h)
        · exact h.elim
      exact (hq'.snd_ne_penultimate ((hAnchor ha).trans (hAnchor hb).symm)).elim
  let g := padOldIn (coreGraph F) (fillers F)
  let q := p.induce (Set.range g) hRange
  have hq : q.IsCycle := by
    apply Walk.IsCycle.of_map (f := (Embedding.induce (Set.range g)).toHom)
    have he : q.map (Embedding.induce (Set.range g)).toHom = p := p.map_induce hRange
    rwa [he]
  let e := g.isoInduceRange.symm
  exact core_cycleFree F (q.map e.toEmbedding.toHom) (hq.map e.injective)

theorem core_card_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) :
    Cardinal.mk (Core F) ≤ κ := by
  have hSpine : Cardinal.mk (Spine (I := I)) ≤ κ := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
    exact (mul_le_mul' hI hκ).trans_eq (Cardinal.mul_eq_self hκ)
  let e (x : Gate F) : Spine (I := I) := (x.1,x.2.val)
  have he : Function.Injective e := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hi : i = j := congrArg (fun p : I × ℕ => p.1) h
    subst j
    have hv : x.val = y.val := congrArg (fun p : I × ℕ => p.2) h
    have he : x = y := Subtype.ext hv
    subst y
    rfl
  have hGate : Cardinal.mk (Gate F) ≤ κ := (Cardinal.mk_le_of_injective he).trans hSpine
  rw [Cardinal.mk_sum]
  simp only [Cardinal.lift_id]
  exact (add_le_add hSpine hGate).trans_eq (Cardinal.add_eq_self hκ)

def leaf (i : I) (n : ℕ) (l : Fin (leafCount (F.bits i n))) :
    PacketExit.Padded (fillers F) := .inr ⟨stem F i n, ULift.up l⟩

def exitAt (i : I) (n : ℕ) : Option (PacketExit.Padded (fillers F)) := by
  classical
  exact if h : n ∈ F.exits i then some (.inl (gate F ⟨i,⟨n,h⟩⟩)) else none

theorem exitAt_some {i : I} {n : ℕ} {y : PacketExit.Padded (fillers F)} :
    exitAt F i n = some y ↔ ∃ h : n ∈ F.exits i, y = .inl (gate F ⟨i,⟨n,h⟩⟩) := by
  classical
  unfold exitAt
  by_cases h : n ∈ F.exits i
  · rw [dite_eq_left h]
    exact ⟨fun he => ⟨h,(Option.some.inj he).symm⟩,fun ⟨_,he⟩ => congrArg some he.symm⟩
  · rw [dite_eq_right h]
    constructor
    · intro he
      cases he
    · rintro ⟨hn,_⟩
      exact (h hn).elim

theorem stem_child_core {i : I} {n : ℕ} (x : Core F) :
    parent F x = some (stem F i n) ↔ x = stem F i (n+1) ∨
      ∃ h : n ∈ F.exits i, x = gate F ⟨i,⟨n,h⟩⟩ := by
  constructor
  · intro h
    cases x with
    | inl p =>
      rcases p with ⟨j,(_|m)⟩
      · obtain ⟨v,_,he⟩ := Option.map_eq_some_iff.mp h
        cases he
      · have he := Sum.inl.inj (Option.some.inj h)
        change (j,m) = (i,n) at he
        cases he
        exact Or.inl rfl
    | inr e =>
      rcases e with ⟨j,m⟩
      have he := Sum.inl.inj (Option.some.inj h)
      change (j,m.val) = (i,n) at he
      have hj : j = i := congrArg Prod.fst he
      subst j
      have hm : m.val = n := congrArg Prod.snd he
      subst n
      exact Or.inr ⟨m.property,rfl⟩
  · rintro (rfl|⟨h,rfl⟩) <;> rfl

theorem stem_child_normal {i : I} {n : ℕ} (y : PacketExit.Padded (fillers F)) :
    child (graph F) (.inl (stem F i n)) ((parent F (stem F i n)).map Sum.inl) y ↔
      y = .inl (stem F i (n+1)) ∨ exitAt F i n = some y ∨
        ∃ l, y = leaf F i n l := by
  classical
  constructor
  · rintro ⟨ha,hp⟩
    rcases y with (y|⟨y,l⟩)
    · change (coreGraph F).Adj (stem F i n) y at ha
      rcases ha with he|he
      · rcases (stem_child_core F y).mp he with rfl|⟨h,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ((exitAt_some F).mpr ⟨h,rfl⟩))
      · exact (hp (congrArg (Option.map Sum.inl) he).symm).elim
    · change stem F i n = y at ha
      subst y
      exact Or.inr (Or.inr ⟨l.down,rfl⟩)
  · intro h
    have liftChild {y : Core F} (hy : parent F y = some (stem F i n)) :
        child (graph F) (.inl (stem F i n)) ((parent F (stem F i n)).map Sum.inl) (.inl y) := by
      refine ⟨Or.inl hy,fun he => ?_⟩
      have hh : some y = parent F (stem F i n) := Option.map_injective Sum.inl_injective he
      have ht := parent_depth F hy
      have hu := parent_depth F hh.symm
      omega
    rcases h with rfl|he|⟨l,rfl⟩
    · exact liftChild rfl
    · obtain ⟨h,rfl⟩ := (exitAt_some F).mp he
      exact liftChild rfl
    · refine ⟨rfl,?_⟩
      intro hh
      obtain ⟨v,_,hv⟩ := Option.map_eq_some_iff.mp hh.symm
      cases hv

def gateCoreRead (g : Gate F) (y : (coreGraph F).neighborSet (gate F g)) :
    Option {i : I // F.up i = some g} := by
  classical
  by_cases hy : parent F y.val = some (gate F g)
  · rcases y with ⟨(⟨i,(_|n)⟩|e),hy'⟩
    · exact some ⟨i,Option.map_injective Sum.inr_injective hy⟩
    · have he : some (Sum.inl (i,n)) = some (Sum.inr g) := hy
      cases he
    · have he : some (Sum.inl (e.1,e.2.val)) = some (Sum.inr g) := hy
      cases he
  · exact none

theorem gateCoreRead_spec (g : Gate F) (y : (coreGraph F).neighborSet (gate F g)) :
    y.val = (gateCoreRead F g y).elim (stem F g.1 g.2.val) (fun i => stem F i.val 0) := by
  classical
  unfold gateCoreRead
  split
  · rename_i h
    rcases y with ⟨(⟨i,(_|n)⟩|e),hy⟩
    · rfl
    · have he : some (Sum.inl (i,n)) = some (Sum.inr g) := h
      cases he
    · have he : some (Sum.inl (e.1,e.2.val)) = some (Sum.inr g) := h
      cases he
  · rename_i h
    rcases y.property with he|he
    · exact (h he).elim
    · exact (Option.some.inj he).symm

theorem gate_degree (g : Gate F) :
    valency (graph F) (.inl (gate F g)) = F.weight g := by
  have he : Function.Injective (gateCoreRead F g) := fun _ _ h =>
    Subtype.ext ((gateCoreRead_spec F g _).trans
      ((congrArg (fun p : Option {i : I // F.up i = some g} =>
        p.elim (stem F g.1 g.2.val) (fun i => stem F i.val 0)) h).trans
          (gateCoreRead_spec F g _).symm))
  have hCore : valency (coreGraph F) (gate F g) ≤ F.weight g := by
    apply (Cardinal.mk_le_of_injective he).trans
    rw [Cardinal.mk_option]
    exact (add_le_add_left (F.enough g) 1).trans_eq (Cardinal.add_one_eq (F.weight_high g).le)
  rw [graph,pad_star_exact]
  change valency (coreGraph F) (gate F g) + Cardinal.mk (F.weight g).out = _
  rw [Cardinal.mk_out]
  exact Cardinal.add_eq_right (F.weight_high g).le hCore

#print axioms stem_child_normal
#print axioms gate_degree

theorem stem_core_finite (i : I) (n : ℕ) :
    valency (coreGraph F) (stem F i n) < ℵ₀ := by
  classical
  let a := stem F i (n+1)
  let b := (parent F (stem F i n)).getD a
  let c := if h : n ∈ F.exits i then gate F ⟨i,⟨n,h⟩⟩ else a
  have hFin : ((coreGraph F).neighborSet (stem F i n)).Finite := by
    refine ((Set.finite_singleton a).union ((Set.finite_singleton b).union
      (Set.finite_singleton c))).subset ?_
    intro x hx
    rcases hx with h|h
    · rcases (stem_child_core F x).mp h with rfl|⟨hh,rfl⟩
      · exact Or.inl rfl
      · refine Or.inr (Or.inr ?_)
        change gate F ⟨i,⟨n,hh⟩⟩ = c
        unfold c
        rw [dite_eq_left hh]
    · exact Or.inr (Or.inl (show x = b by unfold b; rw [h]; rfl))
  let _ := hFin.to_subtype
  exact Cardinal.mk_lt_aleph0

theorem leaf_filler_card (i : I) (n : ℕ) :
    Cardinal.mk (fillers F (stem F i n)) = leafCount (F.bits i n) := by
  change Cardinal.mk (ULift (Fin _)) = _
  rw [Cardinal.mk_uLift,Cardinal.mk_fin,Cardinal.lift_natCast]

theorem stem_finite (i : I) (n : ℕ) :
    valency (graph F) (.inl (stem F i n)) < ℵ₀ := by
  rw [graph,pad_star_exact,leaf_filler_card]
  exact Cardinal.add_lt_aleph0 (stem_core_finite F i n) Cardinal.natCast_lt_aleph0

theorem stem_positive (i : I) (n : ℕ) :
    1 < valency (graph F) (.inl (stem F i n)) := by
  rw [graph,pad_star_exact,leaf_filler_card]
  apply lt_of_lt_of_le ?_ le_add_self
  unfold leafCount
  cases F.bits i n <;> simp

def stemLeaves (i : I) (n : ℕ) :
    ULift.{u} (Fin (leafCount (F.bits i n))) ≃
      LeafSlots (graph F) (.inl (stem F i n)) ((parent F (stem F i n)).map Sum.inl) :=
  Equiv.ofBijective (fun l =>
    ⟨leaf F i n l.down,(stem_child_normal F _).mpr (Or.inr (Or.inr ⟨_,rfl⟩)),
      pad_new_degree (coreGraph F) (fillers F) ⟨stem F i n,ULift.up l.down⟩⟩) ⟨by
        intro l m he
        have h1 := Sum.inr.inj (congrArg (fun p : LeafSlots _ _ _ => p.val) he)
        exact eq_of_heq (Sigma.mk.inj h1).2,
        by rintro ⟨y,hy,hOne⟩
           rcases (stem_child_normal F y).mp hy with rfl|he|⟨l,rfl⟩
           · exact ((stem_positive F i (n+1)).not_ge hOne.le).elim
           · obtain ⟨h,rfl⟩ := (exitAt_some F).mp he
             rw [gate_degree] at hOne
             exact (((F.weight_high ⟨i,⟨n,h⟩⟩).trans' Cardinal.one_lt_aleph0).not_ge hOne.le).elim
           · exact ⟨ULift.up l,rfl⟩⟩

def stemMarker (i : I) (n : ℕ) :
    Marker (graph F) (.inl (stem F i n)) ((parent F (stem F i n)).map Sum.inl) where
  next := .inl (stem F i (n+1))
  bit := F.bits i n
  exit := exitAt F i n
  finite_here := stem_finite F i n
  next_child := (stem_child_normal F _).mpr (Or.inl rfl)
  next_degree := ⟨stem_positive F i (n+1),stem_finite F i (n+1)⟩
  next_unique := by
    intro y hy hd hd'
    rcases (stem_child_normal F y).mp hy with rfl|he|⟨l,rfl⟩
    · rfl
    · obtain ⟨h,rfl⟩ := (exitAt_some F).mp he
      rw [gate_degree] at hd'
      exact ((F.weight_high ⟨i,⟨n,h⟩⟩).not_ge hd'.le).elim
    · rw [show valency (graph F) (leaf F i n l) = 1 from pad_new_degree _ _ _] at hd
      exact (lt_irrefl _ hd).elim
  exit_read := by
    intro y
    constructor
    · intro he
      have hy := (stem_child_normal F y).mpr (Or.inr (Or.inl he))
      obtain ⟨h,rfl⟩ := (exitAt_some F).mp he
      refine ⟨hy,?_⟩
      rw [gate_degree]
      exact F.weight_high _
    · rintro ⟨hy,hd⟩
      rcases (stem_child_normal F y).mp hy with rfl|he|⟨l,rfl⟩
      · exact ((stem_finite F i (n+1)).not_ge hd.le).elim
      · exact he
      · rw [show valency (graph F) (leaf F i n l) = 1 from pad_new_degree _ _ _] at hd
        exact (Cardinal.one_lt_aleph0.not_ge hd.le).elim
  leaves_read := (Cardinal.mk_congr (stemLeaves F i n)).symm.trans (leaf_filler_card F i n)
  no_junk := by
    intro y hy
    rcases (stem_child_normal F y).mp hy with rfl|he|⟨l,rfl⟩
    · exact Or.inl rfl
    · obtain ⟨h,rfl⟩ := (exitAt_some F).mp he
      refine Or.inr (Or.inr ?_)
      rw [gate_degree]
      exact F.weight_high _
    · exact Or.inr (Or.inl (pad_new_degree _ _ _))

def ray (i : I) :
    RayReadout (graph F) (.inl (stem F i 0)) ((parent F (stem F i 0)).map Sum.inl) where
  point n := .inl (stem F i n)
  begins := rfl
  marker n := by
    suffices hh : (parent F (stem F i n)).map Sum.inl =
        previous (fun n => .inl (stem F i n)) ((parent F (stem F i 0)).map Sum.inl) n from
      (stemMarker F i n).reindex rfl hh
    cases n <;> rfl
  next_eq := by
    intro n
    cases n <;> rfl
  injective := fun _ _ h => congrArg Prod.snd (Sum.inl.inj (Sum.inl.inj h))

theorem ray_bits (i : I) (n : ℕ) : (ray F i).bits n = F.bits i n := by
  cases n <;> rfl

theorem ray_exits (i : I) (n : ℕ) : (ray F i).exits n = exitAt F i n := by
  cases n <;> rfl

theorem coded_forest_exists {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hI : Cardinal.mk I ≤ κ)
    (hW : ∀ g, F.weight g < κ) :
    Cardinal.mk (PacketExit.Padded (fillers F)) ≤ κ ∧ CycleFree (graph F) ∧
    ∀ x, valency (graph F) x < κ := by
  refine ⟨pad_card_le _ hκ.le (core_card_le F hκ.le hI) (fun x => ?_),padded_cycleFree F,?_⟩
  · rcases x with (⟨i,n⟩|g)
    · rw [show Cardinal.mk (fillers F (.inl (i,n))) = leafCount (F.bits i n) from leaf_filler_card F i n]
      exact (Cardinal.natCast_lt_aleph0.trans hκ).le
    · change Cardinal.mk (F.weight g).out ≤ κ
      rw [Cardinal.mk_out]
      exact (hW g).le
  · rintro ((⟨i,n⟩|g)|l)
    · exact (stem_finite F i n).trans hκ
    · exact (gate_degree F g).trans_lt (hW g)
    · exact (pad_new_degree (coreGraph F) (fillers F) l).trans_lt (Cardinal.one_lt_aleph0.trans hκ)

#print axioms stemMarker
#print axioms ray
#print axioms ray_bits
#print axioms ray_exits
#print axioms coded_forest_exists

#print axioms core_cycleFree
#print axioms padded_cycleFree
#print axioms core_card_le

end
end IU.Root.BlockIncidence.PacketEncode
