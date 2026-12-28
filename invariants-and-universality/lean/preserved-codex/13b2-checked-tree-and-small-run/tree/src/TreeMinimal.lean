import TreeFall
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

def Terminal (V : ZFCModel.{0}) (A E x : V.obj) :=
  V.mem x A ∧ ∀ y, V.mem y A → ¬ V.atPair E x y

theorem serial_walk (e : ∃ x, V.mem x A)
    (s : ∀ x, V.mem x A → ∃ y, V.mem y A ∧ V.atPair E x y) :
    ∃ b, Branch V A E b := by
  obtain ⟨M,h⟩ := V.relate A A (V.env E) (fun z => V.atPair (z 2) (z 0) (z 1))
    (by int16410)
  change V.Rel A A M (V.atPair E) at h
  obtain ⟨f,m,w⟩ := select h s
  obtain ⟨x,hx⟩ := e
  obtain ⟨b,k,_,run⟩ := V.iterate m hx
  refine ⟨b,k,?_⟩
  intro i hi
  obtain ⟨y,p⟩ := k.2 _ hi
  have eq := map_at k (run _ _ _ _ p (m.2 _ y).2 rfl)
  rw [eq]
  exact w _ y

theorem Branch.large (h : Branch V A E b) (s : V.sub A T) : Branch V T E b :=
  ⟨⟨h.1.1,fun _ m => ⟨s _ (h.1.2 _ m).1,(h.1.2 _ m).2⟩⟩,h.2⟩

theorem minimum (nb : ¬ ∃ b, Branch V T E b) (s : V.sub A T) (m : ∃ x, V.mem x A) :
    ∃ x, Terminal V A E x := by
  by_contra n
  apply nb
  suffices ∃ b, Branch V A E b from this.imp fun _ h => h.large s
  apply serial_walk m
  intro x a
  by_contra k
  exact n ⟨_,a,fun _ c e => k ⟨_,c,e⟩⟩

/-- Partial bottom-up evaluations are allowed only if every relevant
child is already assigned and all child values occur in the parent. -/
def Segment (V : ZFCModel.{0}) (T E p : V.obj) :=
  ∀ x y, V.mem x T → V.atPair p x y →
    (∀ i, V.mem i T → V.atPair E x i → ∃ j, V.atPair p i j) ∧
    ∀ j, V.mem j y ↔ ∃ i, V.mem i T ∧ V.atPair E x i ∧ V.atPair p i j

def Place (V : ZFCModel.{0}) (U T E x y : V.obj) :=
  ∃ p, V.mem p U ∧ Segment V T E p ∧ V.atPair p x y

theorem dPlace (V : ZFCModel.{0}) (U T E x y : Nat) :
    V.D (fun s => Place V (s U) (s T) (s E) (s x) (s y)) := by
  unfold Place Segment
  int16410

theorem unique (m : V.mem x T) (h : Place V U T E x y) (k : Place V U T E x z) :
    y = z := by
  obtain ⟨p,_,hp,a⟩ := h
  obtain ⟨q,_,hq,c⟩ := k
  obtain ⟨B,d⟩ := V.cut T (push p (V.env q)) (fun s =>
    ∃ y z, V.atPair (s 1) (s 0) y ∧ V.atPair (s 2) (s 0) z ∧ y ≠ z) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i T ∧ ∃ y z, V.atPair p i y ∧ V.atPair q i z ∧ y ≠ z at d
  obtain ⟨Z,r,w⟩ := ground_transitive_cover V y
  obtain ⟨C',b⟩ := V.cut Z (push B (push p (V.env q))) (fun s =>
    ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0) ∧
    ∃ v, V.atPair (s 3) x v ∧ s 0 ≠ v) (by int16410)
  change ∀ i, V.mem i C' ↔ V.mem i Z ∧ ∃ x, V.mem x B ∧ V.atPair p x i ∧
    ∃ v, V.atPair q x v ∧ i ≠ v at b
  by_contra n
  have bad {i u v} (t : V.mem i T) (m : V.mem u Z) (e : V.atPair p i u)
      (f : V.atPair q i v) (k : u ≠ v) : V.mem u C' :=
    (b _).mpr ⟨m,i,(d _).mpr ⟨t,_,_,e,f,k⟩,e,v,f,k⟩
  obtain ⟨u,hu,l⟩ := V.laws.foundation _ (nonempty_set (bad m w a c n))
  obtain ⟨t,i,g,h,v,j,k⟩ := (b _).mp hu
  have e := ((d i).mp g).1
  obtain ⟨s₁,b₁⟩ := hp _ _ e h
  obtain ⟨s₂,b₂⟩ := hq _ _ e j
  have agree {i' a' b'} (ht : V.mem i' T) (f : V.atPair E i i')
      (m : V.atPair p i' a') (n : V.atPair q i' b') : a' = b' := by
    have inc := (b₁ _).mpr ⟨_,ht,f,m⟩
    exact Classical.byContradiction fun z => l _ inc (bad ht (r _ t _ inc) m n z)
  apply k
  apply V.laws.ext
  intro o
  rw [b₁,b₂]
  constructor
  · rintro ⟨i',ht,f,m⟩
    obtain ⟨b',n⟩ := s₂ _ ht f
    exact ⟨_,ht,f,(agree ht f m n).symm ▸ n⟩
  rintro ⟨i',ht,f,n⟩
  obtain ⟨a',m⟩ := s₁ _ ht f
  exact ⟨_,ht,f,agree ht f m n ▸ m⟩

end IU13B2.Dyadic.InternalTree
