import FirstCandidate
/-! A transitive candidate in the ambient membership relation. These
rudimentary operations and the two injections on omega are independent
of the forcing. No generic, trace, density or amalgamation is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {U A B X S p x : V.obj}

structure Fragment (V : ZFCModel.{0}) (U : V.obj) : Prop where
  transitive : V.isTrans U
  omega : V.mem V.omega U
  pair : ∀ {a b}, V.mem a U → V.mem b U → V.mem (V.pair a b) U
  join : ∀ {a}, V.mem a U → V.mem (V.sUnion a) U
  diff : ∀ {a b}, V.mem a U → V.mem b U →
    ∃ d, V.mem d U ∧ ∀ t, V.mem t d ↔ V.mem t a ∧ ¬ V.mem t b
  product : ∀ {a b}, V.mem a U → V.mem b U → ∃ t, V.mem t U ∧ V.Product a b t
  above : ∀ {a b}, V.mem a U → V.mem b U →
    ∃ d, V.mem d U ∧ ∀ t, V.mem t d ↔ V.mem t a ∧ V.sub b t
  below : ∀ {a b}, V.mem a U → V.mem b U →
    ∃ d, V.mem d U ∧ ∀ t, V.mem t d ↔ V.mem t a ∧ V.sub t b
  compose : ∀ {a b c f g}, V.mem f U → V.mem g U → V.Map f a b → V.Map g b c →
    ∃ w, V.mem w U ∧ V.Map w a c ∧ ∀ t, V.mem t a → V.app w t = V.app g (V.app f t)
  split : ∃ d o, V.mem d U ∧ V.mem o U ∧ V.Map d V.omega V.omega ∧ V.Map o V.omega V.omega ∧
    V.InjOn d V.omega ∧ V.InjOn o V.omega ∧
    ∀ i j, V.mem i V.omega → V.mem j V.omega → V.app d i ≠ V.app o j

theorem Fragment.empty (c : Fragment V U) : V.mem V.empty U :=
  c.transitive _ c.omega _ V.laws.infinity.1.1

theorem Fragment.ordered (c : Fragment V U) (a : V.mem A U) (b : V.mem B U) :
    V.mem (V.ordered A B) U := c.pair (c.pair a a) (c.pair a b)

theorem Fragment.merge (c : Fragment V U) (a : V.mem A U) (b : V.mem B U) :
    V.mem (V.sUnion (V.pair A B)) U := c.join (c.pair a b)

theorem Fragment.dyadic (c : Fragment V U) (r : V.mem x (C V)) (e : Eventual V V.omega x) :
    V.mem x U := by
  obtain ⟨n,hn,k⟩ := e
  obtain ⟨u,h,t⟩ := trace V x n
  have s := (V.laws.power_spec _ _).mp h
  have a := c.transitive _ c.omega _ hn
  have b : V.mem u U := closed_finite c.empty
    (fun _ _ j m => c.merge j (c.pair (c.transitive _ a _ m) (c.transitive _ a _ m)))
    s (finite_of_le (sub_bound s) hn)
  by_cases l : V.mem n x
  · obtain ⟨w,hw,d⟩ := c.diff c.omega a
    have eq : x = V.sUnion (V.pair u w) := by
      apply V.laws.ext
      intro i
      rw [union_iff,t,d]
      constructor
      · intro g
        by_cases m : V.mem i n
        · exact .inl ⟨m,g⟩
        · exact .inr ⟨(V.laws.power_spec _ _).mp r _ g,m⟩
      · rintro (⟨_,g⟩|⟨g,v⟩)
        · exact g
        · exact (k _ g v).mpr l
    exact eq.symm ▸ c.merge b hw
  · have eq : x = u := by
      apply V.laws.ext
      intro i
      rw [t]
      exact ⟨fun g => ⟨Classical.byContradiction fun m =>
        l ((k i ((V.laws.power_spec _ _).mp r _ g) m).mp g),g⟩,And.right⟩
    exact eq.symm ▸ b

def SmallIn (V : ZFCModel.{0}) (U A : V.obj) :=
  V.mem A U ∧ ∃ f, V.mem f U ∧ V.Map f A V.omega ∧ V.InjOn f A

theorem SmallIn.count (h : SmallIn V U A) : Count V A := by
  obtain ⟨_,f,_,m,i⟩ := h
  exact ⟨f,m,i⟩

theorem small_single (c : Fragment V U) (xU : V.mem x U) : SmallIn V U (V.singleton x) := by
  let f := V.singleton (V.ordered x V.empty)
  have one {a t} (b : V.mem t (V.singleton a)) : t = a :=
    ((V.laws.pair_spec _ _ _).mp b).elim id id
  have self (i) : V.mem i (V.singleton i) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have app : V.app f x = V.empty :=
    V.laws.application _ _ _ (self _) (fun _ b => (ordered_inj (M := V) (one b)).2)
  have u := c.ordered xU c.empty
  refine ⟨c.pair xU xU,f,c.pair u u,⟨?_,?_⟩,fun _ _ h k _ => (one h).trans (one k).symm⟩
  · intro t h
    exact ⟨x,self x,by rw [app]; exact one h⟩
  · intro i h
    rw [one h,app]
    exact ⟨V.laws.infinity.1.1,self _⟩

end IU13B2.Dyadic.FirstTrace
