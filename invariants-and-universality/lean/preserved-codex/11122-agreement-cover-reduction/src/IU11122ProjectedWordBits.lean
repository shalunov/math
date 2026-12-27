import IU11122TotalBaireCode

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- One indexed bit of the retained word after a symbol projection. -/
def WordHit (V : ZFCModel.{0}) (F T x i : V.obj) :=
  ∃ n m p y u, i = V.ordered n m ∧ V.atPair F n p ∧ V.atPair p x y ∧
    V.atPair T y u ∧ V.mem m u

def WordValue (V : ZFCModel.{0}) (F T x i v : V.obj) :=
  (WordHit V F T x i ∧ v = V.one) ∨ (¬ WordHit V F T x i ∧ v = V.empty)

theorem dWordValue (V : ZFCModel.{0}) (F T x i v : Nat) :
    V.D (fun s => WordValue V (s F) (s T) (s x) (s i) (s v)) := by
  unfold WordValue WordHit
  repeat' first | apply D.some | apply D.both | apply D.atPair | apply D.atom | apply D.either | apply D.neg | apply lifteq | apply tOrdered | apply tIndex | apply tOne | apply tEmpty

theorem word_hit_iff (mf : V.Map F V.omega K)
    (pro : ∀ n, V.mem n V.omega → Meas V.toSets S β S β (V.app F n))
    (mt : V.Map T S (V.power V.omega)) (mx : V.mem x S) (mn : V.mem n V.omega) :
    WordHit V F T x (V.ordered n m) ↔ V.mem m (V.app T (V.app (V.app F n) x)) := by
  constructor
  · rintro ⟨u,v,p,y,w,eq,ep,ey,ew,hit⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    obtain rfl := map_at mf ep
    rw [map_at (pro _ mn).1 ey,map_at mt ew]
    exact hit
  intro hit
  obtain ⟨my,edge⟩ := (pro _ mn).1.2 _ mx
  exact ⟨_,_,_,_,_,rfl,(mf.2 _ mn).2,edge,(mt.2 _ my).2,hit⟩

theorem word_bit_graph (V : ZFCModel.{0}) (S F T J : V.obj) :
    ∃ A D, V.Map D S A ∧ ∀ x, V.mem x S → V.Map (V.app D x) J V.two ∧
      ∀ i, V.mem i J → WordValue V F T x i (V.app (V.app D x) i) := by
  obtain ⟨A,ha⟩ := V.map_space J V.two
  let R := fun x d => ∀ i, V.mem i J → ∃ v, V.atPair d i v ∧ WordValue V F T x i v
  obtain ⟨r,rel⟩ := V.relate S A (push J (push F (V.env T)))
    (fun s => ∀ i, V.mem i (s 2) → ∃ v, V.atPair (s 1) i v ∧ WordValue V (s 3) (s 4) (s 0) i v)
    (by repeat' first | apply D.every | apply D.imp | apply D.atom | apply D.some | apply D.both | apply D.atPair | apply dWordValue)
  change V.Rel S A r R at rel
  obtain ⟨D,md,sel⟩ := select rel (by
    intro x _
    obtain ⟨u,h⟩ := V.relate J V.two (push F (push T (V.env x)))
      (fun s => WordValue V (s 2) (s 3) (s 4) (s 0) (s 1)) (dWordValue V 5 6 7 0 1)
    change V.Rel J V.two u (WordValue V F T x) at h
    obtain ⟨d,m,read⟩ := select h (by
      intro i _
      by_cases yes : WordHit V F T x i
      · exact ⟨_,(two_iff V.laws _).mpr (.inr rfl),.inl ⟨yes,rfl⟩⟩
      exact ⟨_,(two_iff V.laws _).mpr (.inl rfl),.inr ⟨yes,rfl⟩⟩)
    exact ⟨_,(ha _).mpr m,fun i mi => ⟨_,(m.2 _ mi).2,read i mi⟩⟩)
  refine ⟨A,D,md,?_⟩
  intro x mx
  have map := (ha _).mp (md.2 _ mx).1
  refine ⟨map,?_⟩
  intro i mi
  obtain ⟨v,edge,wv⟩ := sel x mx i mi
  rw [map_at map edge]
  exact wv

theorem two_value_ext (mu : V.mem u V.two) (mv : V.mem v V.two)
    (eq : u = V.one ↔ v = V.one) : u = v := by
  rcases (two_iff V.laws _).mp mu with rfl|rfl
  · rcases (two_iff V.laws _).mp mv with rfl|rfl
    · rfl
    exact eq.mpr rfl
  exact (eq.mp rfl).symm

structure ProjectedWords (V : ZFCModel.{0}) (S β F T J A D : V.obj) : Prop where
  graph : V.Map D S A
  map : ∀ x, V.mem x S → V.Map (V.app D x) J V.two
  read : ∀ x, V.mem x S → ∀ n m, V.mem n V.omega → V.mem m V.omega →
    (V.app (V.app D x) (V.ordered n m) = V.one ↔ V.mem m (V.app T (V.app (V.app F n) x)))
  obs : ∀ i v, V.mem i J → V.mem v V.two →
    Observed V S β (fun x => V.atPair (V.app D x) i v)

theorem projected_words (jp : V.Product V.omega V.omega J) (rb : Rays V S β)
    (mf : V.Map F V.omega K)
    (pro : ∀ n, V.mem n V.omega → Meas V.toSets S β S β (V.app F n))
    (rt : Rays V (V.power V.omega) γ) (mt : Meas V.toSets S β (V.power V.omega) γ T) :
    ∃ A D, ProjectedWords V S β F T J A D := by
  obtain ⟨A,D,md,val⟩ := word_bit_graph V S F T J
  have read (x) (mx : V.mem x S) (n m) (mn : V.mem n V.omega) (mm : V.mem m V.omega) :
      V.app (V.app D x) (V.ordered n m) = V.one ↔ V.mem m (V.app T (V.app (V.app F n) x)) := by
    rw [← word_hit_iff mf pro mt.1 mx mn]
    rcases (val x mx).2 _ ((jp _).mpr ⟨n,m,mn,mm,rfl⟩) with ⟨yes,eq⟩|⟨no,eq⟩
    · exact iff_of_true eq yes
    exact iff_of_false (fun e => one_ne V.laws (e.symm.trans eq)) no
  refine ⟨A,D,md,fun x mx => (val x mx).1,read,?_⟩
  intro i v mi mv
  obtain ⟨n,m,mn,mm,rfl⟩ := (jp _).mp mi
  have bit := pull_observed (pro n mn) (pull_observed mt (obs_ray rt m))
  have test := obs_or rb.1 (obs_and rb.1 bit (obs_const rb.1 (v = V.one)))
    (obs_and rb.1 (obs_not rb.1 bit) (obs_const rb.1 (v = V.empty)))
  refine obs_congr test ?_
  intro x mx
  have map := (val x mx).1
  have hi := map.2 _ mi
  rw [← read x mx n m mn mm]
  have edge : V.atPair (V.app D x) (V.ordered n m) v ↔
      V.app (V.app D x) (V.ordered n m) = v :=
    ⟨map_at map,fun eq => eq ▸ hi.2⟩
  rw [edge]
  rcases (two_iff V.laws _).mp hi.1 with eq|eq
  · rw [eq]
    exact ⟨fun h => (h.resolve_left (fun t => one_ne V.laws t.1.symm)).2.symm,
      fun h => .inr ⟨(one_ne V.laws).symm,h.symm⟩⟩
  rw [eq]
  exact ⟨fun h => (h.resolve_right (fun t => t.1 rfl)).2.symm,fun h => .inl ⟨rfl,h.symm⟩⟩

end
end IU11122
