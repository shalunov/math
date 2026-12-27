import IU13BLzIntervalsCodes

/-! A single internal sequence for the affine transformations of both
axes. Different positive-height squares are allowed different maps. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t b r d P Q I J N A E x i : M.obj}

def Sequence (M : ZFCModel.{u}) (L : Line M) (I Q N A E : M.obj) : Prop :=
  M.Map E M.omega (M.power Q) ∧ ∀ i, M.mem i M.omega →
    Chart M L.X L.plus L.times L.order L.z I N A i (M.app E i)

theorem interval_at (l : L.Valid) (n : Naturals M L N) (m : M.mem i M.omega) :
    ∃ a J, M.mem a L.X ∧ L.add (M.app N (M.succ i)) a = L.z ∧
      L.lt a (M.app N (M.succ i)) ∧ Segment M L.X L.order a (M.app N (M.succ i)) J := by
  have h := M.laws.infinity.1.2 _ m
  obtain ⟨a,z,e⟩ := l.neg _ (n.map.2 _ h).1
  obtain ⟨D,p⟩ := segment L a (M.app N (M.succ i))
  exact ⟨a,D,z,e,positive_half l n h (M.succ_ne _) z e,p⟩

theorem affine_sequence (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (n : Naturals M L N) (u : Segment M L.X L.order L.z L.o I)
    (si : Subspace M I t r) (hq : M.Product I I Q) (A : M.obj) :
    ∃ E, Sequence M L I Q N A E := by
  obtain ⟨R,H⟩ := chart_relation L I N A Q
  exact select H fun j m => by
    obtain ⟨a,D,z,e,h,w⟩ := interval_at l n m
    obtain ⟨s,_,d',_⟩ := subspace (M := M) D t
    obtain ⟨f,_,home,v⟩ := affine_homeo l top h u w si d'
    obtain ⟨W,p,q⟩ := inverse_relation hq home.fwd.1 A
    exact ⟨W,(M.laws.power_spec _ _).mpr p,encode_chart l n m z e u w home.fwd.1 v q⟩

theorem on_interval {a Z D s : M.obj}
    (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (n : Naturals M L N) (u : Segment M L.X L.order L.z L.o I) (si : Subspace M I t r)
    (seq : Sequence M L I Q N A E) (m : M.mem i M.omega)
    (z : M.mem a L.X) (eq : L.add (M.app N (M.succ i)) a = L.z)
    (w : Segment M L.X L.order a (M.app N (M.succ i)) J) (sj : Subspace M J t s)
    (p : M.Product J J Z) (k : Part M Z A D) :
    ∃ f g, Homeo M I r J s f g ∧ Affine M L a (M.app N (M.succ i)) I f ∧
      SquareInverse M I f D (M.app E i) := by
  have h := positive_half l n (M.laws.infinity.1.2 _ m) (M.succ_ne _) z eq
  obtain ⟨f,g,home,v⟩ := affine_homeo l top h u w si sj
  have read := decode_chart l n m z eq v (seq.2 i m)
  refine ⟨f,g,home,v,fun x y hx hy => (read x y hx hy).trans ?_⟩
  exact ⟨fun a' => (k _).mpr ⟨(p _).mpr ⟨_,_,(home.fwd.1.2 _ hx).1,
    (home.fwd.1.2 _ hy).1,rfl⟩,a'⟩,fun a' => ((k _).mp a').2⟩

theorem sequence_tests (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) (n : Naturals M L N)
    (u : Segment M L.X L.order L.z L.o I) (si : Subspace M I t r) (C : Generated M I r d)
    (seq : Sequence M L I Q N A E) (sect : Sections M L.X b A) (test : Tests M L.X t b A)
    (m : M.mem i M.omega) :
    M.sub (M.app E i) Q ∧ Sections M I d (M.app E i) ∧ Tests M I r d (M.app E i) := by
  obtain ⟨a,J',z,eq,_,w⟩ := interval_at l n m
  obtain ⟨s,_,sj,H⟩ := subspace (M := M) J' t
  obtain ⟨Z,p⟩ := M.cartesian J' J'
  obtain ⟨D,k⟩ := part (M := M) Z A
  obtain ⟨_,_,home,_,read⟩ := on_interval l top n u si seq m z eq w sj p k
  obtain ⟨_,a',b'⟩ := restriction_tests l top B n sect test
    (M.laws.infinity.1.2 _ m) z eq w p k sj H
  exact ⟨(M.laws.power_spec _ _).mp (seq.1.2 _ m).1,transport_tests home C H read a' b'⟩

theorem affine_equivalence (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (n : Naturals M L N) (hp : M.Product L.X L.X P) (a' : M.sub A P)
    (u : Segment M L.X L.order L.z L.o I) (si : Subspace M I t r) (hq : M.Product I I Q)
    (seq : Sequence M L I Q N A E) :
    BorelSquare M P t A ↔ ∀ j, M.mem j M.omega → BorelSquare M Q r (M.app E j) := by
  constructor
  · intro h j hj
    obtain ⟨a,J',z,eq,_,w⟩ := interval_at l n hj
    obtain ⟨s,_,sj,_⟩ := subspace (M := M) J' t
    obtain ⟨Z,p⟩ := M.cartesian J' J'
    obtain ⟨D,k⟩ := part (M := M) Z A
    obtain ⟨f,_,home,v,_⟩ := on_interval l top n u si seq hj z eq w sj p k
    have read := decode_chart l n hj z eq v (seq.2 j hj)
    obtain ⟨_,inc,id'⟩ := inclusion (X := L.X) sj (fun _ h' => ((w _).mp h').1)
    obtain ⟨g,m,o⟩ := composition home.fwd inc
    obtain ⟨W,b',q⟩ := square_pull hq hp m h
    have eval (x') (l' : M.mem x' I) : M.app g x' = M.app f x' :=
      (o _ l').trans (id' _ (home.fwd.1.2 _ l').1)
    have e : W = M.app E j := by
      apply square_ext hq b'.1 ((M.laws.power_spec _ _).mp (seq.1.2 _ hj).1)
      intro x y hx hy
      rw [q _ _ hx hy,eval _ hx,eval _ hy,read _ _ hx hy]
    exact e ▸ b'
  · intro h
    apply of_restrictions l top n hp a'
    intro j hj ne a J' Z D s d' z eq w p k sj _
    obtain rfl|⟨i',m,rfl⟩ := M.pred _ hj
    · exact (ne rfl).elim
    obtain ⟨_,_,home,_,read⟩ := on_interval l top n u si seq m z eq w sj p k
    exact of_inverse home hq p (fun _ y => ((k _).mp y).1) read (h _ m)

end IU13B.ModelBT.Line.Intervals
