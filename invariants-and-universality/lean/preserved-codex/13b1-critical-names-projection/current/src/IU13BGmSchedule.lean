import IU13BGmResponse
import Iteration16410

/-! Zero or more passes may separate two emitted letters. Legality asks
for the increasing enumeration of all emitting rounds, of length omega.
A run which eventually passes forever is therefore illegal. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {f g a b a' b' : M.obj}

def schedule (M : ZFCModel.{u}) (w e f : M.obj) :=
  M.Map f w e ∧ (∀ z, M.mem z e → ∃ i, M.atPair f i z) ∧
    ∀ i j s t, M.atPair f i s → M.atPair f j t → (M.mem i j ↔ M.mem s t)

def reads (M : ZFCModel.{u}) (w f u a : M.obj) :=
  M.sub a w ∧ ∀ i z, M.atPair f i z → (M.mem i a ↔ M.mem z u)

def output (M : ZFCModel.{u}) (w e u v a b : M.obj) :=
  ∃ f, schedule M w e f ∧ reads M w f u a ∧ reads M w f v b

theorem output_def (M : ZFCModel.{u}) (w e u v a b : Nat) :
    M.D (fun s => output M (s w) (s e) (s u) (s v) (s a) (s b)) := by
  unfold output schedule reads
  sets16410

theorem make_read (M : ZFCModel.{u}) {e f : M.obj} (p : schedule M M.omega e f) (u : M.obj) :
    ∃ a, reads M M.omega f u a := by
  obtain ⟨a,q⟩ := M.cut M.omega (push f (M.env u))
    (fun s => ∃ z, M.atPair (s 1) (s 0) z ∧ M.mem z (s 2)) (by int16410)
  change ∀ i, M.mem i a ↔ M.mem i M.omega ∧ ∃ z, M.atPair f i z ∧ M.mem z u at q
  refine ⟨a,fun _ t => ((q _).mp t).1,?_⟩
  intro i z h
  rw [q]
  constructor
  · rintro ⟨_,w,l,k⟩
    exact ((map_at p.1 l).symm.trans (map_at p.1 h)) ▸ k
  · exact fun t => ⟨(pair_domain p.1 h).1,z,h,t⟩

theorem unskipped (hu : real M u) (hv : real M v) : output M M.omega M.omega u v u v := by
  obtain ⟨r,t⟩ := M.relate M.omega M.omega (M.env M.omega)
    (fun s => s 0 = s 1) (by int16410)
  change M.Rel M.omega M.omega r (fun i j => i = j) at t
  obtain ⟨f,m,h⟩ := select t (fun i hi => ⟨_,hi,rfl⟩)
  have eq (i j) (q : M.atPair f i j) := (h i (pair_domain m q).1).trans (map_at m q)
  refine ⟨f,⟨m,?_,?_⟩,⟨(M.laws.power_spec _ _).mp hu,?_⟩,(M.laws.power_spec _ _).mp hv,?_⟩
  · exact fun i hi => ⟨i,by simpa only [← h i hi] using (m.2 i hi).2⟩
  · intro i j s t p q
    rw [eq i s p,eq j t q]
  · intro i z p
    rw [eq _ _ p]
  · intro i z p
    rw [eq _ _ p]

theorem schedule.agree (he : real M e) (he' : real M e')
    (p : schedule M M.omega e f) (q : schedule M M.omega e' g)
    (hn : M.mem n M.omega) (h : same M (M.app f n) e e') :
    ∀ j, M.mem j n → M.app f j = M.app g j := by
  obtain ⟨T,t⟩ := M.cut n (push f (M.env g))
    (fun s => ∃ a b, M.atPair (s 1) (s 0) a ∧ M.atPair (s 2) (s 0) b ∧ ¬a = b)
    (by int16410)
  have o := M.omega_ord
  have low := o.1 _ hn
  have r (i) (hi : M.mem i n) : M.mem i T ↔ ¬M.app f i = M.app g i := by
    rw [t]
    constructor
    · rintro ⟨_,a,b,l,k,d⟩
      change M.atPair f i a at l
      change M.atPair g i b at k
      rw [map_at p.1 l,map_at q.1 k]
      exact d
    · exact fun d => ⟨hi,_,_,(p.1.2 _ (low _ hi)).2,(q.1.2 _ (low _ hi)).2,d⟩
  intro j hj
  apply Classical.byContradiction
  intro no
  obtain ⟨i,hi,min⟩ := M.laws.foundation T (nonempty_set ((r _ hj).mpr no))
  have it := ((t _).mp hi).1
  have prev (k) (hk : M.mem k i) : M.app f k = M.app g k :=
    Classical.byContradiction fun d => min _ hk ((r _ (o.2.1 _ hn _ it _ hk)).mpr d)
  obtain ⟨l,a⟩ := p.1.2 _ (low _ it)
  obtain ⟨k,b⟩ := q.1.2 _ (low _ it)
  have lim := (p.2.2 _ _ _ _ a (p.1.2 _ hn).2).mp it
  rcases o.2.2 _ _ ((M.laws.power_spec _ _).mp he _ l)
      ((M.laws.power_spec _ _).mp he' _ k) with d|d|d
  · exact (r _ it).mp hi d
  · obtain ⟨z,v⟩ := q.2.1 _ ((h _ lim).mp l)
    have zi := (q.2.2 _ _ _ _ v b).mpr d
    have w := (prev z zi).trans (map_at q.1 v)
    have y := (p.1.2 z (o.1 _ (low _ it) _ zi)).2
    have m := (p.2.2 _ _ _ _ y a).mp zi
    rw [w] at m
    exact not_self M _ m
  · have fn := (M.laws.power_spec _ _).mp he _ (p.1.2 _ hn).1
    obtain ⟨z,v⟩ := p.2.1 _ ((h _ (o.2.1 _ fn _ lim _ d)).mpr k)
    have zi := (p.2.2 _ _ _ _ v a).mpr d
    have w := (prev z zi).symm.trans (map_at p.1 v)
    have y := (q.1.2 z (o.1 _ (low _ it) _ zi)).2
    have m := (q.2.2 _ _ _ _ y b).mp zi
    rw [w] at m
    exact not_self M _ m

end IU13B.ModelBT.Wadge
