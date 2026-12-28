import LoomInterrogate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open BinaryNames (Below)
open Fragment

def Board (V : ZFCModel.{0}) (U P D R T : V.obj) :=
  Basis V U ∧ V.mem P U ∧ V.mem D U ∧ V.isTrans D ∧ V.mem R U ∧ RoomFor V P D R ∧
    V.mem T U ∧ LocalRows V U P R T ∧ Questions V U

theorem marking (o : Board V U P D R T) (g : FilterOver V U P F)
    (m : V.mem x D) (n : V.mem y D) :
    Mark V F T x y ↔
    (∀ a, V.mem a x → ∃ b, Read.Live V F y b ∧ Mark V F T a b) ∧
    (∀ b, Read.Live V F y b → ∃ a, V.mem a x ∧ Mark V F T a b) := by
  obtain ⟨c,p,d,u,h,r,i,l,op⟩ := o
  have ask (x y) (s : V.mem x D) (t : V.mem y D) :=
    op _ _ _ _ p i (c.transitive _ d _ s) (c.transitive _ d _ t)
  have read := fun {a b} => selected_iff (x := a) (y := b) c l h i r g
  constructor
  · rintro ⟨q,k,w⟩
    have step := l.paired _ _ _ (g.sub _ k) w
    constructor
    · intro a z
      exact read.mp (decision (φ := fun t => Vote V P T t a y) g
        (ask _ _ (u _ m _ z) n).2.1 ⟨_,k,fun _ t => step.1 _ _ t z⟩)
    intro b b₀
    have b₁ := Read.stays u n b₀
    obtain ⟨_,j,e⟩ := b₀
    obtain ⟨_,f,a,t⟩ := lower_pair g k j
    obtain ⟨_,v,_,v₀,v₁⟩ := decision (φ := fun t => Seats V T t x b) g
      (ask _ _ m b₁).2.2 ⟨_,f,fun _ t' => step.2 _ _ _ (finer t' a) (finer t' t) e⟩
    exact ⟨_,v₀,_,v,v₁⟩
  rintro ⟨j,e⟩
  obtain ⟨a,k,w|w⟩ := meet_question (φ := fun t => Ticket V P T t x y) g
    (ask _ _ m n).1 (fun _ t => ticket c r l h i m n t)
  · exact ⟨_,k,w⟩
  rcases w with ⟨_,z,t⟩|⟨_,_,z,t,y₀⟩
  · obtain ⟨_,v,b',_,a₀,e₀,q⟩ := read.mpr (j _ z)
    obtain ⟨_,_,k₀,l₀⟩ := lower_pair g k v
    exact (t ⟨_,k₀,b',_,finer l₀ a₀,e₀,l.below c h i r l₀ q⟩).elim
  obtain ⟨_,v,_,b',q⟩ := e _ ⟨_,g.weaker _ _ k z.2.1 z.2.2,t⟩
  obtain ⟨_,_,k₀,l₀⟩ := lower_pair g k b'
  exact (y₀ ⟨_,k₀,_,v,l.below c h i r l₀ q⟩).elim

theorem local_truth (o : Board V U P D R T) (g : FilterOver V U P F)
    (e : Read.Evaluation V U F S v) (m : V.mem x D) (n : V.mem y D) :
    Mark V F T x y ↔ x = V.app v y := by
  have c := o.1.transitive
  have i := o.2.2.1
  have u := o.2.2.2.1
  obtain ⟨B,h⟩ := V.cut D (push D (push F (push T (V.env v)))) (fun s =>
    ∃ y, V.mem y (s 1) ∧ ¬(Mark V (s 2) (s 3) (s 0) y ↔ V.atPair (s 4) y (s 0)))
    (by unfold Mark; loomFO)
  change ∀ x, V.mem x B ↔ V.mem x D ∧ ∃ y, V.mem y D ∧
    ¬(Mark V F T x y ↔ V.atPair v y x) at h
  have iff₀ {a b} (z : V.mem b D) : V.atPair v b a ↔ a = V.app v b :=
    ⟨fun t => (map_at e.map t).symm,fun t => t.symm ▸ (e.map.2 _ (c _ i _ z)).2⟩
  have bad {x y} (a : V.mem x D) (b : V.mem y D)
      (z : ¬(Mark V F T x y ↔ x = V.app v y)) : V.mem x B :=
    (h _).mpr ⟨a,y,b,fun t => z (t.trans (iff₀ b))⟩
  by_contra z
  obtain ⟨a,w,l⟩ := V.laws.foundation B (nonempty_set (bad m n z))
  obtain ⟨a₀,b,b₀,k⟩ := (h _).mp w
  have step (x y) (t : V.mem x a) (j : Read.Live V F b y) :
      Mark V F T x y ↔ x = V.app v y :=
    Classical.byContradiction fun r => l _ t (bad (u _ a₀ _ t) (Read.stays u b₀ j) r)
  apply k
  rw [iff₀ b₀,marking o g a₀ b₀]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply V.laws.ext
    intro x
    rw [e.rule _ (c _ i _ b₀)]
    constructor
    · intro t
      obtain ⟨_,j,r₀⟩ := h₁ _ t
      exact ⟨_,j,((step _ _ t j).mp r₀).symm⟩
    rintro ⟨y,j,rfl⟩
    obtain ⟨_,t,r₀⟩ := h₂ _ j
    exact (step _ _ t j).mp r₀ ▸ t
  intro eq
  constructor
  · intro x t
    obtain ⟨_,j,rfl⟩ := (e.rule _ (c _ i _ b₀) _).mp (eq ▸ t)
    exact ⟨_,j,(step _ _ t j).mpr rfl⟩
  intro y j
  have t := (e.rule _ (c _ i _ b₀) _).mpr ⟨_,j,rfl⟩
  rw [←eq] at t
  exact ⟨_,t,(step _ _ t j).mpr rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
