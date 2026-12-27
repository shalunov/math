import Absolute16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage

namespace Readback
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {x y z f A B S T : M.obj}

theorem World.ext (h : World M D) (a : D x) (b : D y) :
    (∀ t, D t → (M.mem t x ↔ M.mem t y)) ↔ x=y := by
  exact ⟨fun p => M.laws.ext _ _ fun t =>
    ⟨fun m => (p t (h.down a m)).mp m,fun m => (p t (h.down b m)).mpr m⟩,
    fun e _ _ => by rw [e]⟩

theorem World.ordParts (h : World M D) (a : D (M.ordered x y)) : D x ∧ D y := by
  have b := h.down a ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨h.down b ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    h.down b ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

namespace U
variable {R : Family}

theorem zero (i : Nat) : U (fun M _ s => s i=M.empty) := by
  have w : U (fun M _ s => ¬∃ x, M.mem x (s i) ∧ x=x) := by
    apply U.neg;apply U.exIn;apply U.eq
  exact w.congr fun M _ _ _ _ =>
    ⟨fun n => M.laws.ext _ _ fun x => iff_of_false (fun m => n ⟨_,m,rfl⟩)
      (M.laws.empty_spec x),fun e ⟨x,m,_⟩ => M.laws.empty_spec x (e ▸ m)⟩

macro "rb16410" : tactic => `(tactic|
  repeat first | apply U.mem | apply U.eq | apply U.zero | apply U.sub
               | apply U.both | apply U.either | apply U.iff | apply U.neg
               | apply U.imp | apply U.allIn | apply U.exIn | apply U.every | apply U.some)

theorem pair (z i j : Nat) : U (fun M _ s => s z=M.pair (s i) (s j)) := by
  have p : U (fun M D s => ∀ x, D x → (M.mem x (s z) ↔ x=s i ∨ x=s j)) := by rb16410
  apply p.congr
  intro M D h s b
  constructor
  · intro u;apply M.laws.ext
    intro x;rw [M.laws.pair_spec]
    exact ⟨fun m => (u _ (h.down (b _) m)).mp m,by
      rintro (rfl|rfl) <;> apply (u _ (b _)).mpr <;> simp⟩
  intro e x _; rw [e,M.laws.pair_spec]

theorem ordered (z i j : Nat) : U (fun M _ s => s z=M.ordered (s i) (s j)) := by
  have p : U (fun M D s => ∃ x, D x ∧ ∃ y, D y ∧ x=M.pair (s i) (s i) ∧
      y=M.pair (s i) (s j) ∧ s z=M.pair x y) := by
    apply U.some;apply U.some;apply U.both;apply pair;apply U.both <;> apply pair
  apply p.congr
  intro M D h s b
  refine ⟨fun ⟨_,_,_,_,rfl,rfl,e⟩ => e, fun e => ?_⟩
  exact ⟨_,h.down (b z) (by rw [e];exact (M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    _,h.down (b z) (by rw [e];exact (M.laws.pair_spec _ _ _).mpr (.inr rfl)),rfl,rfl,e⟩

theorem atp (f i j : Nat) : U (fun M _ s => M.atPair (s f) (s i) (s j)) := by
  have p : U (fun M _ s => ∃ x, M.mem x (s f) ∧ x=M.ordered (s i) (s j)) := by
    apply U.exIn;apply ordered
  exact p.congr fun _ _ _ _ _ => ⟨fun ⟨_,m,rfl⟩ => m,fun m => ⟨_,m,rfl⟩⟩

theorem allAt (f i : Nat) (h : U (fun M D s => R M D (fun k => s (k+1)) (s 0))) :
    U (fun M D s => ∀ x, M.atPair (s f) (s i) x → R M D s x) :=
  (every (R := fun M D s x => M.atPair (s f) (s i) x → R M D s x)
    ((atp (f+1) (i+1) 0).imp h)).congr fun _ _ a _ b =>
    ⟨fun g x u => g x (a.right (b _) u) u,fun g x _ => g x⟩

theorem exAt (f i : Nat) (h : U (fun M D s => R M D (fun k => s (k+1)) (s 0))) :
    U (fun M D s => ∃ x, M.atPair (s f) (s i) x ∧ R M D s x) :=
  (some (R := fun M D s x => M.atPair (s f) (s i) x ∧ R M D s x)
    ((atp (f+1) (i+1) 0).both h)).congr
    fun _ _ a _ b => ⟨fun ⟨x,_,m,v⟩ => ⟨x,m,v⟩,fun ⟨x,m,v⟩ => ⟨x,a.right (b _) m,m,v⟩⟩

theorem succ (z i : Nat) : U (fun M _ s => s z=M.succ (s i)) := by
  have p : U (fun M D s => ∀ x, D x → (M.mem x (s z) ↔ M.mem x (s i) ∨ x=s i)) := by rb16410
  apply p.congr
  intro M D h s b
  constructor
  · intro u;apply M.laws.ext
    intro x; rw [M.mem_succ]
    exact ⟨fun m => (u _ (h.down (b _) m)).mp m,by
      rintro (m|rfl)
      · exact (u _ (h.down (b _) m)).mpr (.inl m)
      exact (u _ (b _)).mpr (.inr rfl)⟩
  intro e x _; rw [e,M.mem_succ]

theorem indset (i : Nat) : U (fun M _ s => M.inductiveSet (s i)) := by
  have p : U (fun M _ s => (∃ x, M.mem x (s i) ∧ x=M.empty) ∧
      ∀ x, M.mem x (s i) → ∃ y, M.mem y (s i) ∧ y=M.succ x) := by
    apply U.both; apply U.exIn;apply zero
    apply U.allIn; apply U.exIn;apply succ
  exact p.congr fun _ _ _ _ _ => by simp [Sets.inductiveSet]

theorem omega (i : Nat) : U (fun M _ s => s i=M.omega) := by
  have p : U (fun M D s => M.inductiveSet (s i) ∧
      ∀ x, D x → M.inductiveSet x → M.sub (s i) x) := by
    apply U.both;apply indset;apply U.every;apply U.imp;apply indset;apply U.sub
  apply p.congr; intro M D h s _
  exact ⟨fun t => M.laws.ext _ _ fun _ =>
    ⟨t.2 _ h.nat M.laws.infinity.1 _,M.laws.infinity.2 _ t.1 _⟩,fun e => by
      rw [e];exact ⟨M.laws.infinity.1,fun x _ => M.laws.infinity.2 x⟩⟩

theorem natMem (i : Nat) : U (fun M _ s => M.mem (s i) M.omega) := by
  have p : U (fun M D s => ∃ x, D x ∧ x=M.omega ∧ M.mem (s i) x) := by
    apply U.some;apply U.both; apply omega;apply U.mem
  exact p.congr fun _ _ h _ _ => ⟨fun ⟨_,_,rfl,m⟩ => m,fun m => ⟨_,h.nat,rfl,m⟩⟩

theorem allNat (h : U (fun M D s => R M D (fun k => s (k+1)) (s 0))) :
    U (fun M D s => ∀ x, M.mem x M.omega → R M D s x) :=
  (every (R := fun M D s x => M.mem x M.omega → R M D s x) ((natMem 0).imp h)).congr
    fun _ _ a _ _ => ⟨fun g x u => g x (a.down a.nat u) u,fun g x _ => g x⟩
theorem exNat (h : U (fun M D s => R M D (fun k => s (k+1)) (s 0))) :
    U (fun M D s => ∃ x, M.mem x M.omega ∧ R M D s x) :=
  (some (R := fun M D s x => M.mem x M.omega ∧ R M D s x) ((natMem 0).both h)).congr
    fun _ _ a _ _ => ⟨fun ⟨x,_,m,v⟩ => ⟨x,m,v⟩,fun ⟨x,m,v⟩ => ⟨x,a.down a.nat m,m,v⟩⟩
end U
end Readback
end IU16410.Construct
