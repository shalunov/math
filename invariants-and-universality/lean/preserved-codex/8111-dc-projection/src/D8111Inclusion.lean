import D8111Ranked

/-! The only data of an inclusion are a transitive membership
embedding and the common omega. In particular, preservation of the
nonstandard arithmetic, tree test, and emptiness are conclusions. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

structure Inclusion (I M : Model.{u}) where
  map : I.obj → M.obj
  inj : ∀ x y, map x = map y → x = y
  mem : ∀ x y, M.mem (map x) (map y) ↔ I.mem x y
  transitive : ∀ y z, M.mem z (map y) → ∃ x, z = map x
  omega : map I.omega = M.omega

variable {I : Model.{u}}
namespace Inclusion
variable (E : Inclusion I M)

theorem image (a : I.obj) (z : M.obj) :
    M.mem z (E.map a) ↔ ∃ x, I.mem x a ∧ z = E.map x := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := E.transitive _ _ h
    exact ⟨x,(E.mem _ _).mp h,rfl⟩
  rintro ⟨x,h,rfl⟩; exact (E.mem _ _).mpr h
theorem empty : E.map I.empty = M.empty := by
  apply M.ext
  intro z
  rw [E.image]
  exact iff_of_false (fun ⟨x,h,_⟩ => I.empty_spec x h) (M.empty_spec z)
theorem pair (a b : I.obj) : E.map (I.pair a b) = M.pair (E.map a) (E.map b) := by
  apply M.ext
  intro z
  rw [E.image,M.pair_spec]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact (I.pair_spec _ _ _).mp h |>.imp (congrArg E.map) (congrArg E.map)
  rintro (rfl|rfl)
  · exact ⟨a,(I.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
  exact ⟨b,(I.pair_spec _ _ _).mpr (.inr rfl),rfl⟩
theorem ord (a b : I.obj) : E.map (I.ordered a b) = M.ordered (E.map a) (E.map b) := by
  unfold Sets.ordered Sets.singleton; rw [E.pair,E.pair,E.pair]
theorem union (a : I.obj) : E.map (I.sUnion a) = M.sUnion (E.map a) := by
  apply M.ext
  intro z
  rw [E.image,M.union_spec]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨y,v,w⟩ := (I.union_spec _ _).mp h
    exact ⟨_,(E.mem _ _).mpr v,(E.mem _ _).mpr w⟩
  rintro ⟨y,h,k⟩
  obtain ⟨b,v,rfl⟩ := (E.image _ _).mp h
  obtain ⟨x,w,rfl⟩ := (E.image _ _).mp k
  exact ⟨x,(I.union_spec _ _).mpr ⟨b,v,w⟩,rfl⟩

def num (n : N I) : N M :=
  ⟨E.map n.v,by rw [← E.omega]; exact (E.mem _ _).mpr n.ok⟩
theorem onto (n : N M) : ∃ i, n = E.num i := by
  have h := n.ok
  rw [← E.omega] at h
  obtain ⟨i,v,g⟩ := (E.image _ _).mp h
  exact ⟨⟨i,v⟩,N.ext g⟩
theorem eqN (i j) : E.num i = E.num j ↔ i = j :=
  ⟨fun h => N.ext (E.inj _ _ (congrArg N.v h)),congrArg E.num⟩
theorem ltN (i j) : E.num i < E.num j ↔ i < j := E.mem _ _
theorem leN (i j) : E.num i ≤ E.num j ↔ i ≤ j := or_congr (E.eqN _ _) (E.ltN _ _)
theorem zero : E.num 0 = 0 := N.ext E.empty
theorem succ (i) : E.num (S i) = S (E.num i) := by
  apply N.ext
  change E.map (I.succ i.v) = M.succ (E.map i.v)
  unfold Sets.succ Sets.singleton
  rw [E.union,E.pair,E.pair]
theorem one : E.num 1 = 1 := by change E.num (S 0) = S 0; rw [E.succ,E.zero]

theorem transport_pick {A B : Type u} (f : A → B) (d : A) (P : A → Prop) (Q : B → Prop)
    (h : ∀ a b, f a = f b → a = b) (e : ∀ a, Q (f a) ↔ P a)
    (l : ∀ y, Q y → ∃ a, y = f a) :
    f (pick d P) = pick (f d) Q := by
  apply (pick_iff _ _ _).mpr
  rcases (pick_iff d P _).mp rfl with ⟨m,n⟩|⟨v,w⟩
  · refine .inl ⟨(e _).mpr m,?_⟩
    intro y r
    obtain ⟨x,rfl⟩ := l y r
    exact congrArg f (n x ((e x).mp r))
  refine .inr ⟨congrArg f v,?_⟩
  rintro ⟨y,b,c⟩
  obtain ⟨a,rfl⟩ := l _ b
  exact w ⟨a,(e _).mp b,fun x k => h _ _ (c _ ((e _).mpr k))⟩

theorem read_eq (a b : I.obj) : E.map (read I a b) = read M (E.map a) (E.map b) := by
  unfold IU823FO.read
  rw [← E.empty]
  apply transport_pick E.map _ _ _ E.inj
  · intro z
    unfold Sets.atPair
    rw [← E.ord,E.mem]
  intro y h
  obtain ⟨v,d⟩ := E.transitive _ _ h
  have p := (M.pair_spec (M.singleton (E.map b)) (M.pair (E.map b) y) _).mpr (.inr rfl)
  change M.mem (M.pair (E.map b) y) (M.ordered (E.map b) y) at p
  rw [show M.ordered (E.map b) y = E.map v from d] at p
  obtain ⟨z,t⟩ := E.transitive _ _ p
  have k := (M.pair_spec (E.map b) y y).mpr (.inr rfl)
  rw [t] at k
  exact E.transitive _ _ k

theorem norm (x : I.obj) : E.num (asN I x) = asN M (E.map x) := by
  by_cases h : I.mem x I.omega
  · have v : M.mem (E.map x) M.omega := E.omega ▸ (E.mem _ _).mpr h
    unfold asN
    rw [dite_eq_left h,dite_eq_left v]; rfl
  have v : ¬M.mem (E.map x) M.omega := by rw [← E.omega,E.mem]; exact h
  unfold asN
  rw [dite_eq_right h,dite_eq_right v,E.zero]

theorem val_eq (x : I.obj) (n : N I) :
    E.num (val I x n) = val M (E.map x) (E.num n) := by
  rw [val,E.norm,E.read_eq]; rfl

end Inclusion
end IU8111DC
