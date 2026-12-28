import RiseOld
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

def Located (V : ZFCModel.{0}) (a R A D x v r : V.obj) :=
  V.mem x R ∧ V.mem x A ∧ V.mem x D ∧ V.atPair x a v ∧ Bank13B2.Prefix V x a r

def Sheet (V : ZFCModel.{0}) (a R A D N : V.obj) :=
  ∀ v r, V.atPair N v r ↔ ∃ x, Located V a R A D x v r

theorem dLocated (V : ZFCModel.{0}) (a R A D x v r : Nat) :
    V.D (fun e => Located V (e a) (e R) (e A) (e D) (e x) (e v) (e r)) := by
  unfold Located Bank13B2.Prefix
  int16410

theorem dSheet (V : ZFCModel.{0}) (a R A D N : Nat) :
    V.D (fun e => Sheet V (e a) (e R) (e A) (e D) (e N)) := by
  unfold Sheet
  apply ZFCModel.D.every; apply ZFCModel.D.every; apply ZFCModel.D.iff; apply ZFCModel.D.atPair
  apply ZFCModel.D.some; apply dLocated

theorem sheets (V : ZFCModel.{0}) (a R A : V.obj) :
    ∃ X, ∀ D, ∃ N, V.mem N X ∧ Sheet V a R A D N := by
  let Y := V.sUnion R
  let B := Cross.children V Y
  obtain ⟨T,t⟩ := V.cartesian B (V.power Y)
  refine ⟨V.power T,?_⟩
  intro D
  obtain ⟨N,r⟩ := V.relate B (V.power Y) (push a (push R (push A (V.env D))))
    (fun e => ∃ x, Located V (e 2) (e 3) (e 4) (e 5) x (e 0) (e 1))
    (by apply ZFCModel.D.some; apply dLocated)
  change V.Rel B (V.power Y) N (fun i j => ∃ x, Located V a R A D x i j) at r
  refine ⟨_,(V.laws.power_spec _ _).mpr (fun _ m => (t _).mpr (r.1 _ m)),?_⟩
  intro v u
  constructor
  · intro w
    obtain ⟨_,_,b,c,h⟩ := r.1 _ w
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
    exact (r.2 _ _ b c).mp w
  rintro ⟨x,h⟩
  have y : V.sub x Y := fun _ m => (V.laws.union_spec _ _).mpr ⟨_,h.1,m⟩
  have z : V.mem v B := by
    let k : V.atPair Y a v := y _ h.2.2.2.1
    exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,k,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  exact (r.2 _ _ z ((V.laws.power_spec _ _).mpr
    (fun _ i => y _ ((h.2.2.2.2 _).mp i).1))).mpr ⟨_,h⟩

theorem batch (a R : V.obj) (c : Count V A) :
    ∃ B, Count V B ∧ ∀ D, V.mem D A → ∃ N, V.mem N B ∧ Sheet V a R A D N := by
  obtain ⟨X,t⟩ := sheets V a R A
  obtain ⟨_,r⟩ := V.relate A X (push a (push R (V.env A)))
    (fun s => Sheet V (s 2) (s 3) (s 4) (s 0) (s 1)) (by apply dSheet)
  change V.Rel A X _ (Sheet V a R A) at r
  obtain ⟨w,m,l⟩ := select r (fun x _ => t x)
  obtain ⟨H,b⟩ := image_graph m
  obtain ⟨_,e,g⟩ := b c
  exact ⟨_,e,fun _ n => ⟨_,(g _).mpr ⟨_,n,rfl⟩,l _ n⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
