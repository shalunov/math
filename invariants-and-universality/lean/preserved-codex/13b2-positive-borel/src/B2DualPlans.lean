import B2FiniteChallenge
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

structure openPlan (V : ZFCModel.{0}) (P T J z G K F A f : V.obj) : Prop where
  start : V.mem z G
  inside : V.sub G P
  bound : V.Ordinal K
  ranks : V.Map F G K
  turns : ∀ x, V.mem x A ↔ V.mem x G ∧ V.mem x T
  policy : V.Map f A G
  lower : ∀ x, V.mem x A → V.atPair J x (V.app f x) ∧
    V.mem (V.app F (V.app f x)) (V.app F x)
  opponent : ∀ x y, V.mem x G → ¬V.mem x T → V.mem y P → V.atPair J x y →
    V.mem y G ∧ V.mem (V.app F y) (V.app F x)

structure closedPlan (V : ZFCModel.{0}) (P T J z G A f : V.obj) : Prop where
  start : V.mem z G
  inside : V.sub G P
  turns : ∀ x, V.mem x A ↔ V.mem x G ∧ ¬V.mem x T
  policy : V.Map f A G
  move : ∀ x, V.mem x A → V.atPair J x (V.app f x)
  opponent : ∀ x y, V.mem x G → V.mem x T → V.mem y P → V.atPair J x y → V.mem y G

theorem legal_plans (z : V.mem a P) :
    (∃ G K F A f, openPlan V P T J a G K F A f) ∨
    (∃ G A f, closedPlan V P T J a G A f) := by
  classical
  have bp : V.sub V.empty P := fun x k => (V.laws.empty_spec x k).elim
  obtain ⟨G,K,F,r,b,_⟩ := reach_region_least V P T V.empty J bp
  by_cases u : V.mem a G
  · left
    obtain ⟨A,f,l,m,h⟩ := reach_policy r
    refine ⟨G,K,F,A,f,u,r.2.1,r.1,r.2.2.1.map,?_,m,h,?_⟩
    · intro x
      rw [l]
      exact ⟨fun q => ⟨q.1,q.2.1⟩,fun q => ⟨q.1,q.2,V.laws.empty_spec x⟩⟩
    intro x y p q v e
    have j := r.2.2.1.map
    rcases r.2.2.2 _ _ (j.2 _ p).2 with w|⟨w,_⟩|⟨_,s⟩
    · exact (V.laws.empty_spec _ w).elim
    · exact (q w).elim
    obtain ⟨l,_,_,t,c⟩ := s y v e
    exact ⟨l,by rwa [map_at j t]⟩
  right
  obtain ⟨U,j⟩ := V.cut P (V.env G) (fun s => ¬V.mem (s 0) (s 1)) (by sets16410)
  change ∀ x, V.mem x U ↔ V.mem x P ∧ ¬V.mem x G at j
  obtain ⟨A,h⟩ := V.cut U (V.env T) (fun s => ¬V.mem (s 0) (s 1)) (by sets16410)
  change ∀ x, V.mem x A ↔ V.mem x U ∧ ¬V.mem x T at h
  obtain ⟨R,d⟩ := V.relate A U (V.env J) (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel A U R (V.atPair J) at d
  obtain ⟨f,m,v⟩ := select d (by
    intro x l
    obtain ⟨p,q⟩ := (h _).mp l
    obtain ⟨xp,g⟩ := (j _).mp p
    by_contra no
    apply g
    refine b.2.2 _ xp (.inr ⟨q,?_⟩)
    intro y yp e
    by_contra w
    exact no ⟨y,(j _).mpr ⟨yp,w⟩,e⟩)
  refine ⟨U,A,f,(j _).mpr ⟨z,u⟩,fun _ w => ((j _).mp w).1,h,m,v,?_⟩
  intro x y p q w e
  obtain ⟨xp,g⟩ := (j _).mp p
  exact (j y).mpr ⟨w,fun yg => g (b.2.2 _ xp (.inl ⟨q,y,yg,e⟩))⟩


end IU13B2.Dyadic.InternalTree.Loom
