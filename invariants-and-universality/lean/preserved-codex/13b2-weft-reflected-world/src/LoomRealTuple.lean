import LoomInternalTuple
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

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

def TapeOf (V : ZFCModel.{0}) (π g f t : V.obj) :=
  ∀ i a n, V.atPair g i a → V.mem n V.omega →
    (Bit V π t i n ↔ ∃ v, V.atPair f a v ∧ V.mem n v)

theorem encode_tuple (d : Grid V π) (m : V.Map g V.omega A) (f : V.obj) :
    ∃ t, V.mem t (C V) ∧ TapeOf V π g f t := by
  obtain ⟨t,h⟩ := V.cut V.omega (push π (push g (V.env f)))
    (fun s => ∃ i a n v, V.atPair (s 2) i a ∧ V.atPair (s 3) a v ∧ V.mem n v ∧ Address V (s 1) i n (s 0))
    (by unfold Address; int16410)
  change ∀ b, V.mem b t ↔ V.mem b V.omega ∧
    ∃ i a n v, V.atPair g i a ∧ V.atPair f a v ∧ V.mem n v ∧ Address V π i n b at h
  refine ⟨_,(V.laws.power_spec _ _).mpr (fun _ y => ((h _).mp y).1),?_⟩
  intro i a n r b
  constructor
  · rintro ⟨_,l,y⟩
    obtain ⟨_,_,_,_,_,w,k,u,e⟩ := (h _).mp l
    obtain ⟨rfl,rfl⟩ := d.unique y e
    obtain rfl := (map_at m r).symm.trans (map_at m w)
    exact ⟨_,k,u⟩
  rintro ⟨_,k,u⟩
  obtain ⟨j,l,v⟩ := d.total (pair_domain m r).1 b
  exact ⟨j,(h _).mpr ⟨l,_,_,_,_,r,k,u,v⟩,v⟩

def Playback (V : ZFCModel.{0}) (π i f : V.obj) :=
  BorelMap V f ∧ ∀ t, V.mem t (C V) → ∀ n, V.mem n V.omega →
    (V.mem n (V.app f t) ↔ Bit V π t i n)

theorem playback (V : ZFCModel.{0}) (π i : V.obj) : ∃ f, Playback V π i f := by
  obtain ⟨_,h⟩ := V.relate (C V) (C V) (push V.omega (push π (V.env i)))
    (fun s => ∀ n, V.mem n (s 2) → (V.mem n (s 1) ↔ Bit V (s 3) (s 0) (s 4) n))
    (by unfold Bit Address; int16410)
  change V.Rel (C V) (C V) _ (fun t y => ∀ n, V.mem n V.omega → (V.mem n y ↔ Bit V π t i n)) at h
  obtain ⟨f,m,v⟩ := select h fun t _ => by
    obtain ⟨y,w⟩ := V.cut V.omega (push π (push t (V.env i)))
      (fun s => Bit V (s 1) (s 2) (s 3) (s 0)) (by unfold Bit Address; int16410)
    exact ⟨_,(V.laws.power_spec _ _).mpr (fun _ u => ((w _).mp u).1),
      fun _ j => (w _).trans (and_iff_right j)⟩
  refine ⟨_,borel_map ⟨m,?_⟩,v⟩
  intro n j
  exact (event_hit (V := V) (Address V π i n)
    (V.cut V.omega (push π (push i (V.env n))) (fun s => Address V (s 1) (s 2) (s 3) (s 0))
      (by unfold Address; int16410))).agree fun _ r => (v _ r n j).symm

theorem playback_eq {J : V.obj} (a : TapeOf V π g f t) (w : V.atPair g i x) (d : V.Map f J (C V))
    (p : V.mem x J) (t₀ : V.mem t (C V)) (r : Playback V π i v) :
    V.app v t = V.app f x := by
  apply V.laws.ext
  intro n
  by_cases j : V.mem n V.omega
  · rw [r.2 _ t₀ _ j,a _ _ _ w j]
    exact ⟨fun ⟨_,u,l⟩ => (map_at d u).symm ▸ l,fun l => ⟨_,(d.2 _ p).2,l⟩⟩
  exact iff_of_false (fun k => j ((V.laws.power_spec _ _).mp (r.1.1.2 _ t₀).1 _ k))
    (fun k => j ((V.laws.power_spec _ _).mp (d.2 _ p).1 _ k))

end IU13B2.Dyadic.InternalTree.Loom
