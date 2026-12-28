import FragDefeat
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

def Request (V : ZFCModel.{0}) (o c Q i z : V.obj) :=
  ∃ a b q s J L, i = V.ordered a b ∧ z = V.ordered q L ∧ q = V.ordered s J ∧
    Defeat V o c Q a b s J L

theorem requests (W : Stock V) (H : V.obj) :
    Enough V H (Collects V H (Request V V.omega (C V) W.Q)) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨r,b⟩ := V.relate T H (push V.omega (push (C V) (V.env W.Q)))
    (fun e => Request V (e 2) (e 3) (e 4) (e 0) (e 1)) (by
      change V.D (fun e => Request V (e 5) (e 6) (e 7) (e 0) (e 1))
      unfold Request
      repeat first | apply dDefeat | apply D.orderedEq | apply D.both | apply D.some)
  exact collect t b

def LocalFailure (W : Stock V) (U a b : V.obj) :=
  ∃ s J L, V.mem s U ∧ V.mem J U ∧ V.mem L U ∧
    Cross.Packet W a s J L ∧ ∀ t K, V.mem (V.ordered t K) b →
      ¬ (Compare V V.omega (C V) a s (V.sUnion (V.pair J K)) t K ∨
         Compare V V.omega (C V) L t (V.sUnion (V.pair K J)) s J)

theorem Universe.subset (h : Universe V k χ H) (a : V.mem X H) (b : V.sub Y X) :
    V.mem Y H := by
  obtain ⟨U,t,m,e⟩ := (h.member _).mp a
  exact h.subset_member t e fun i hi => t _ m _ (b i hi)

variable {l : List Formula} {W : Stock V}
theorem local_failure (d : Collapse V H A T f l) (h : Universe V k χ H)
    (w : V.mem W.Q H) (p : V.Product (C V) (C V) X) (u : V.mem X H)
    (c : Collects V H (Request V V.omega (C V) W.Q) A) (m : V.mem a A) (n : V.mem b A) :
    Cross.Failure W a b ↔ LocalFailure W T a b := by
  constructor
  · intro fail
    obtain ⟨s,J,L,lift⟩ := (failure W).mp fail
    have q := (defeat W).mp lift
    have bound := h.transitive _ w _ ((stock_pair _ _ _).mpr q.1.1)
    have labels : V.mem L H := by
      apply h.subset u
      intro i hi
      obtain ⟨x,hx,e⟩ := q.1.2.1.1 _ hi
      exact (p _).mpr ⟨_,_,((W.handsets _).mp q.1.1.2.1).1 _ hx,(q.1.2.1.2 _ hx).1,e⟩
    obtain ⟨z,mz,a',b',q',s',J',L',e,rfl,rfl,F⟩ := c a b m n
      ⟨_,h.ordered bound labels,a,b,_,s,J,L,rfl,rfl,rfl,lift⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    have k := (defeat W).mp F
    obtain ⟨r,g⟩ := d.unpack mz
    obtain ⟨i,j⟩ := d.unpack r
    obtain ⟨v,y⟩ := (W.handsets _).mp k.1.1.2.1
    have inT (x) (m : V.mem x A) (b : V.app f x = x) : V.mem x T := by
      have w := (d.maps.1.2 _ m).1
      rwa [b] at w
    exact ⟨s',J',L',inT _ i (d.stem_fixed (W := W) k.1.1.1 i),
      inT _ j (d.hand_fixed (W := W) k.1.1.2.1 j),
      inT _ g (d.map_fixed (Cross.finite_count y) v k.1.2.1 g),k⟩
  rintro ⟨s,J,L,_,_,_,u⟩
  exact ⟨s,J,L,u⟩

end IU13B2.Dyadic.Fragment
