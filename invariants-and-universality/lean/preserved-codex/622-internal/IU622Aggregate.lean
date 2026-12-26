import IU622Table
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

theorem pair_components (Z : ZF M) {p x y : M.obj} (h : M.atPair p x y) :
    M.mem x (M.sUnion (M.sUnion p)) ∧ M.mem y (M.sUnion (M.sUnion p)) := by
  have g := (Z.union p (M.pair x y)).mpr ⟨_,h,(Z.pair _ _ _).mpr (.inr rfl)⟩
  exact ⟨(Z.union _ _).mpr ⟨_,g,(Z.pair _ _ _).mpr (.inl rfl)⟩,
    (Z.union _ _).mpr ⟨_,g,(Z.pair _ _ _).mpr (.inr rfl)⟩⟩

def Project (M : Sets) (g h : M.obj) : Prop :=
  ∀ p q, M.atPair h p q ↔ ∃ t, M.atPair g (M.ordered p t) q

theorem project (Z : ZF M) (g : M.obj) : ∃ h, Project M g h := by
  let s : Nat → M.obj := fun _ => g
  let e : Env M (M.obj × M.obj × M.obj) := ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  have X : V e (fun v => v.2.1) := ⟨1,fun _ => rfl⟩
  have Y : V e (fun v => v.2.2) := ⟨0,fun _ => rfl⟩
  have G : V e (fun _ => g) := ⟨3,fun _ => rfl⟩
  let b := M.sUnion (M.sUnion g)
  have p : D e (fun v => ∃ t, M.atPair g (M.ordered v.2.1 t) v.2.2) := by
    have q : D e (fun v => ∃ t z, z = M.ordered v.2.1 t ∧ M.atPair g z v.2.2) := by
      apply D.ex
      apply D.ex
      exact (V.ordered Z X.up.up (last e).up (last e.up)).and
        (V.atPair Z G.up.up (last e.up) Y.up.up)
    exact q.congr fun _ => ⟨fun ⟨t,_,rfl,k⟩ => ⟨t,k⟩,fun ⟨t,k⟩ => ⟨t,_,rfl,k⟩⟩
  have h := table Z (M.sUnion (M.sUnion b)) b s
    (fun x y => ∃ t, M.atPair g (M.ordered x t) y) p
  obtain ⟨T,hT,_⟩ := h (by
    rintro x y ⟨t,k⟩
    obtain ⟨a,c⟩ := pair_components Z k
    exact ⟨(pair_components Z (p:=b) (x:=x) (y:=t) a).1,c⟩)
  exact ⟨T,hT⟩

/-- Actual functions and actual surjections between two model sets. -/
theorem indices (Z : ZF M) {n b : M.obj} (hn : M.mem n M.omega)
    (hb : M.Ordinal b) :
    (∃ S W, WellOrders M W S ∧ ∀ a, M.mem a S ↔ M.Map a n b) ∧
    (∃ S W, WellOrders M W S ∧ ∀ t, M.mem t S ↔ M.Map t n b ∧ M.Onto t n b) := by
  let s := push n (fun _ => b)
  let e : Env M M.obj := ⟨fun x => push x s⟩
  have X : V e id := ⟨0,fun _ => rfl⟩
  have N : V e (fun _ => n) := ⟨1,fun _ => rfl⟩
  have B : V e (fun _ => b) := ⟨2,fun _ => rfl⟩
  let c := M.power (box M n b)
  constructor
  · obtain ⟨S,hS⟩ := separate Z s c _ (V.map Z X N B)
    obtain ⟨W,hW,_⟩ := lex_order Z hn hb (fun a h => ((hS a).mp h).2)
    exact ⟨S,W,hW,fun a => (hS _).trans ⟨And.right,fun p => ⟨map_bound Z p (fun _ k => k),p⟩⟩⟩
  · obtain ⟨S,hS⟩ := separate Z s c _ (V.onto Z X N B)
    obtain ⟨W,hW,_⟩ := lex_order Z hn hb (fun a h => ((hS a).mp h).2.1)
    exact ⟨S,W,hW,fun a => (hS _).trans ⟨And.right,fun p => ⟨map_bound Z p.1 (fun _ k => k),p⟩⟩⟩

/-- Membership in the aggregate at arity m, without a code parameter. -/
def AnyBad (M : Sets) (u : Mode) (E C D F δ κ m x y : M.obj) : Prop :=
  ∃ i n a t, Test M u E C D F δ κ M.omega m i n a t x y

variable {u : Mode}
namespace Data
variable (L : Data M u)

/-- A *single* family coded in the model, with four successive internal
unions. The indexing sets of the outer two unions are δ and ω. At each
(n,m), the two inner index sets have internal lexicographic well-orders.
No enumeration of the output sets or choice of real representatives occurs. -/
theorem aggregate (Z : ZF M) :
    ∃ G T A N H,
      (∀ p q, M.atPair G p q ↔ InTable M u L.E L.C L.D L.F L.δ L.κ M.omega p q) ∧
      Project M G T ∧ Project M T A ∧ Project M A N ∧ Project M N H ∧
      (∀ m x y, M.atPair H m (M.ordered x y) ↔ AnyBad M u L.E L.C L.D L.F L.δ L.κ m x y) ∧
      ∀ m n, M.mem m M.omega → M.mem n M.omega →
        ∃ S W U V, WellOrders M W S ∧ WellOrders M V U ∧
          (∀ a, M.mem a S ↔ M.Map a n L.κ) ∧
          (∀ t, M.mem t U ↔ M.Map t n m ∧ M.Onto t n m) ∧
          ∀ i a t x, M.mem i L.δ → M.mem a S → M.mem t U → M.Map x m L.C →
            ∃ B, M.AtMost B M.omega ∧
              ∀ y, M.mem y B ↔ M.atPair G (entry M m i n a t) (M.ordered x y) := by
  obtain ⟨G,hG,_⟩ := L.incidence Z
  obtain ⟨T,hT⟩ := project Z G
  obtain ⟨A,hA⟩ := project Z T
  obtain ⟨N,hN⟩ := project Z A
  obtain ⟨H,hH⟩ := project Z N
  have eq := fun m i n a t x y =>
    (hG (entry M m i n a t) (M.ordered x y)).trans (decode Z)
  refine ⟨G,T,A,N,H,hG,hT,hA,hN,hH,?_,?_⟩
  · intro m x y
    exact (hH _ _).trans (exists_congr fun i => (hN _ _).trans
      (exists_congr fun n => (hA _ _).trans (exists_congr fun a =>
        (hT _ _).trans (exists_congr fun t => eq m i n a t x y))))
  · intro m n hm hn
    obtain ⟨S,W,hW,hS⟩ := (indices Z hn L.rows).1
    obtain ⟨U,V,hV,hU⟩ := (indices Z hn (nat_ord Z m hm)).2
    refine ⟨S,W,U,V,hW,hV,hS,hU,?_⟩
    intro i a t x hi ha ht hx
    have p := (hS _).mp ha
    have q := (hU _).mp ht
    obtain ⟨B,hB,c⟩ := L.countable_last Z hi hn p q.1 hx
    refine ⟨B,c,?_⟩
    intro y
    rw [hB,eq]
    exact ⟨fun z => ⟨hm,hi,hn,p,q.1,q.2,hx,z⟩,fun z => z.2.2.2.2.2.2.2⟩

end Data
end IU622
