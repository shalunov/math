import FirstMaster
/-! Internal choice of refinements from a coded enumeration. A row with
a non-dense target may be skipped, so the family may list all internal
subsets of a candidate order. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.FirstTrace
variable {V M : ZFCModel.{0}}

variable {S B w K u f p : V.obj}

def Move (V : ZFCModel.{0}) (S w a b : V.obj) :=
  ∃ n m p q D, a = V.ordered n p ∧ V.atPair w n D ∧ m = V.succ n ∧
    b = V.ordered m q ∧ V.sub p q ∧ (DenseIn V S D → V.mem q D)

theorem choose_move (hw : V.Map w V.omega B) (hK : V.Product V.omega S K) :
    ∃ u, V.Map u K K ∧ ∀ z, V.mem z K → Move V S w z (V.app u z) := by
  obtain ⟨R,r⟩ := V.relate K K (push S (V.env w))
    (fun s => Move V (s 2) (s 3) (s 0) (s 1)) (by unfold Move DenseIn; sets16410)
  change V.Rel K K R (Move V S w) at r
  apply select r
  intro z hz
  obtain ⟨n,p,hn,hp,rfl⟩ := (hK z).mp hz
  have ex : ∃ q, V.mem q S ∧ V.sub p q ∧ (DenseIn V S (V.app w n) → V.mem q (V.app w n)) := by
    by_cases d : DenseIn V S (V.app w n)
    · obtain ⟨q,t,l⟩ := d.2 p hp
      exact ⟨q,d.1 _ t,l,fun _ => t⟩
    · exact ⟨p,hp,fun _ t => t,fun g => (d g).elim⟩
  obtain ⟨q,m,l,j⟩ := ex
  exact ⟨_,(hK _).mpr ⟨_,_,V.laws.infinity.1.2 _ hn,m,rfl⟩,
    n,_,p,q,_,rfl,(hw.2 _ hn).2,rfl,rfl,l,j⟩

theorem run_schedule (hw : V.Map w V.omega B) (hp : V.mem p S) :
    ∃ f, V.Map f V.omega S ∧ V.app f V.empty = p ∧ ∀ n, V.mem n V.omega →
      V.sub (V.app f n) (V.app f (V.succ n)) ∧
      (DenseIn V S (V.app w n) → V.mem (V.app f (V.succ n)) (V.app w n)) := by
  obtain ⟨K,k⟩ := V.cartesian V.omega S
  obtain ⟨u,m,step⟩ := choose_move hw k
  have zero := V.laws.infinity.1.1
  have init := (product_entry k _ _).mpr ⟨zero,hp⟩
  obtain ⟨v,track,run⟩ := V.iterate m init
  have start := map_at track run.1
  have next (n a) (hn : V.mem n V.omega) (eq : V.app v n = V.ordered n a) :
      ∃ b, V.app v (V.succ n) = V.ordered (V.succ n) b ∧ V.sub a b ∧
        (DenseIn V S (V.app w n) → V.mem b (V.app w n)) := by
    obtain ⟨i,_,x,y,D,e,l,rfl,t,j,d⟩ := step _ (track.2 _ hn).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (eq.symm.trans e)
    rw [map_at hw l]
    exact ⟨y,(V.run_eval m track run _ hn).trans t,j,d⟩
  have rows : ∀ n, V.mem n V.omega → ∃ a, V.app v n = V.ordered n a := by
    have e : ∀ n, V.mem n V.omega → ∃ a b, V.atPair v n b ∧ b = V.ordered n a := by
      refine V.induct (V.env v)
        (fun s => ∃ a b, V.atPair (s 1) (s 0) b ∧ b = V.ordered (s 0) a) (by int16410)
        ⟨p,_,run.1,rfl⟩ ?_
      rintro n hn ⟨a,b,t,j⟩
      have g : V.app v n = V.ordered n a := (map_at track t).trans j
      obtain ⟨y,l,_⟩ := next _ _ hn g
      exact ⟨y,_,(track.2 _ (V.laws.infinity.1.2 _ hn)).2,l⟩
    intro n hn
    obtain ⟨a,b,t,j⟩ := e n hn
    exact ⟨a,(map_at track t).trans j⟩
  obtain ⟨R,d⟩ := V.relate V.omega S (V.env v)
    (fun s => ∃ b, V.atPair (s 2) (s 0) b ∧ b = V.ordered (s 0) (s 1)) (by int16410)
  change V.Rel V.omega S R (fun n a => ∃ b, V.atPair v n b ∧ b = V.ordered n a) at d
  obtain ⟨f,hf,g⟩ := select d (fun n hn => by
    obtain ⟨a,e⟩ := rows _ hn
    have c := (track.2 _ hn).1
    rw [e] at c
    exact ⟨a,((product_entry k _ _).mp c).2,_,(track.2 _ hn).2,e⟩)
  have proj (n) (hn : V.mem n V.omega) : V.app v n = V.ordered n (V.app f n) := by
    obtain ⟨_,t,j⟩ := g n hn
    exact (map_at track t).trans j
  refine ⟨f,hf,(ordered_inj (M := V) ((proj _ zero).symm.trans start)).2,?_⟩
  intro n hn
  obtain ⟨b,l,x,y⟩ := next _ _ hn (proj n hn)
  rw [(ordered_inj (M := V) ((proj _ (V.laws.infinity.1.2 _ hn)).symm.trans l)).2]
  exact ⟨x,y⟩

structure Walk (V : ZFCModel.{0}) (S B p f : V.obj) : Prop where
  desc : Desc V f
  rows : V.Map f V.omega S
  start : V.app f V.empty = p
  meets : ∀ D, V.mem D B → DenseIn V S D → Visits V f D

theorem walk_onto (sub : V.sub S (pres V).carrier) (hp : V.mem p S)
    (hw : V.Map w V.omega B) (onto : V.Onto w V.omega B) : ∃ f, Walk V S B p f := by
  obtain ⟨f,m,t,d⟩ := run_schedule hw hp
  have broaden : V.Map f V.omega (pres V).carrier :=
    ⟨m.1,fun n hn => ⟨sub _ (m.2 _ hn).1,(m.2 _ hn).2⟩⟩
  refine ⟨f,⟨broaden,fun n hn => (d n hn).1⟩,m,t,?_⟩
  intro D h dense
  obtain ⟨n,hn,rfl⟩ := onto D h
  exact ⟨_,V.laws.infinity.1.2 _ hn,(d n hn).2 dense⟩

theorem walk_small (sub : V.sub S (pres V).carrier) (hp : V.mem p S)
    (small : Count V B) (ne : ∃ D, V.mem D B) : ∃ f, Walk V S B p f := by
  obtain ⟨w,h,o⟩ := onto_of_small small ne
  exact walk_onto sub hp h o

end IU13B2.Dyadic.FirstTrace
