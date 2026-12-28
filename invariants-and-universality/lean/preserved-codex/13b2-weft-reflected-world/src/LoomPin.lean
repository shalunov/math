import LoomJoin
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

open Fragment

def Pin (V : ZFCModel.{0}) (P Q N s a : V.obj) :=
  (∃ J q, V.mem q Q ∧ q = V.ordered s J ∧ Support V P N a q ∧
    ∀ x, V.mem x J → Has V a x) ∨
  (∀ q, V.mem q Q → StemAt V s q → ∀ t, V.mem t P → V.atPair N q t → Clash V a t)

theorem pin_up (l : Pin V P Q N s a) (d : V.sub a b) : Pin V P Q N s b := by
  rcases l with ⟨J,q,h,k,⟨_,z,w,u⟩,r⟩|l
  · refine .inl ⟨_,_,h,k,⟨_,z,w,down u d⟩,?_⟩
    intro x e
    obtain ⟨_,f⟩ := r _ e
    exact ⟨_,d _ f⟩
  right
  intro q i n t j y
  obtain ⟨_,_,_,m,g,ne⟩ := l _ i n _ j y
  exact ⟨_,_,_,d _ m,g,ne⟩

theorem hands_inside (r : FirstTrace.Roster V U X P) (q₀ : Portion V U W.Q Q)
    (h : V.mem (V.ordered s H) Q) : V.sub H X ∧ FiniteSet V H := by
  obtain ⟨u,k⟩ := (q₀ _).mp h
  obtain ⟨l,b⟩ := (W.handsets _).mp ((stock_pair W _ _).mp k).2.1
  have j := r.model.transitive
  exact ⟨fun _ m => (r.points _).mpr ⟨j _ (components j u).2 _ m,l _ m⟩,b⟩

theorem cover_hand (r : FirstTrace.Roster V U X P) (z : V.mem p P)
    (e : V.sub H X) (m : FiniteSet V H) :
    ∃ a, V.mem a P ∧ V.sub p a ∧ ∀ x, V.mem x H → Has V a x := by
  obtain ⟨K,l⟩ := V.cut (V.power X) (push p (V.env P))
    (fun s => ∃ a, V.mem a (s 2) ∧ V.sub (s 1) a ∧ ∀ x, V.mem x (s 0) → Has V a x)
    (by unfold Has; int16410)
  have i := (l _).mpr (show V.mem V.empty (V.power X) ∧
    ∃ a, V.mem a P ∧ V.sub p a ∧ ∀ x, V.mem x V.empty → Has V a x from
    ⟨(V.laws.power_spec _ _).mpr (fun _ u => (V.laws.empty_spec _ u).elim),
      _,z,fun _ u => u,fun _ u => (V.laws.empty_spec _ u).elim⟩)
  refine ((l _).mp (closed_finite i ?_ e m)).2
  intro B x j y
  obtain ⟨c,b,h,v,t⟩ := (l _).mp j
  obtain ⟨a,n,u,w⟩ := r.hit h y
  refine (l _).mpr ⟨(V.laws.power_spec _ _).mpr ?_,_,n,down v u,?_⟩
  · intro q o
    exact ((V.adjoin_iff _ _ _).mp o).elim ((V.laws.power_spec _ _).mp c _) (fun eq => eq.symm ▸ y)
  intro q o
  rcases (V.adjoin_iff _ _ _).mp o with b|rfl
  · obtain ⟨_,g⟩ := t _ b
    exact ⟨_,u _ g⟩
  exact w

theorem pin_dense (r : FirstTrace.Roster V U X P) (q₀ : Portion V U W.Q Q)
    (N s : V.obj) (z : V.mem p P) : ∃ b, V.mem b P ∧ V.sub p b ∧ Pin V P Q N s b := by
  by_cases t : ∀ q, V.mem q Q → StemAt V s q → ∀ t, V.mem t P → V.atPair N q t → Clash V p t
  · exact ⟨_,z,fun _ m => m,.inr t⟩
  push Not at t
  obtain ⟨q,j,⟨J,rfl⟩,a,k,m,d⟩ := t
  obtain ⟨l,u⟩ := hands_inside r q₀ j
  obtain ⟨b,g,y,x⟩ := cover_hand r (r.union_mem z k d) l u
  have h := graph_union (r.ok z) (r.ok k) d
  exact ⟨_,g,down h.2.1.2.2 y,.inl ⟨_,_,j,rfl,⟨_,k,m,down h.2.2.2.2 y⟩,x⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
