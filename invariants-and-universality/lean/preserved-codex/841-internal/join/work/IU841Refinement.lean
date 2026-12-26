import IU841Columns
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}


theorem trackedReindex (z : d.ZF) {v : NatI z → Money z} (tv : tracked z v)
    (σ : NatI z → NatI z) (R : M → M → Prop) (dr : IU842.D₂ R)
    (eq : ∀ i : NatI z, ∀ j, R i.val j ↔ j = (σ i).val) :
    tracked z (fun i => v (σ i)) := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,fa,ea⟩ := tv
  let P (i x : M) := ∃ j, R i j ∧ IU842.G a j x
  have dp : IU842.D₂ P := by
    unfold IU842.D₂
    apply IU842.D.ex
    apply IU842.D.and
    · exact dr.atArgs _ _
    · fm
  have test (i : NatI z) (x : M) : P i.val x ↔ x = (v (σ i)).val := by
    constructor
    · rintro ⟨j,r,t⟩
      rw [(eq _ _).mp r] at t
      exact fa.unique t (ea _) (σ i).nat
    · rintro rfl
      exact ⟨_,(eq _ _).mpr rfl,ea _⟩
  obtain ⟨f,ff,ef⟩ := (zf842 z).assign d.w P dp (IU842.cut d.z d.w)
    (fun i ni => ⟨_,(test ⟨i,ni⟩ _).mpr rfl,fun _ t => (test ⟨i,ni⟩ _).mp t⟩)
    (fun _ _ _ ⟨_,_,e⟩ => (fa.typed e).2)
  exact ⟨f,ff,fun i => (ef _ _).mpr ⟨i.nat,(test i _).mpr rfl⟩⟩

theorem twiceDiv (h : d.Inputs K) (a : Money h.zf) (n : NatI h.zf) :
    (a+a).divN (denomPos h n.next) = a.divN (denomPos h n) := by
  apply Mass.ext
  apply (zf842 h.zf).cutExt ((a+a).divN (denomPos h n.next)).ok (a.divN (denomPos h n)).ok
  intro b c bc
  let p := Q.ofRat (zf842 h.zf) bc
  have e : Mass.real (p.timesN (Dn h n.next)) =
      Mass.real (p.timesN (Dn h n)) + Mass.real (p.timesN (Dn h n)) := by
    rw [← realAdd h.zf]
    have eq : Dn h n.next * p.n * (p.d * p.d) =
        (Dn h n*p.n*p.d+Dn h n*p.n*p.d)*p.d := by
      rw [denomStep,add_mul,add_mul,add_mul,← mul_assoc]
    exact le_antisymm (Mass.realLe eq.le) (Mass.realLe eq.ge)
  rw [show IU842.G _ b c ↔ _ from Mass.readDiv (a+a) (denomPos h n.next) p,
    show IU842.G _ b c ↔ _ from Mass.readDiv a (denomPos h n) p,
    Mass.read_lt,Mass.read_lt,e]
  exact ⟨fun lt => lt_of_not_ge fun ge => lt.not_ge (add_le_add ge ge),
    fun lt => add_lt_add lt lt⟩

theorem layerIff (h : d.Inputs K) (ff : fn (el X) d.num f)
    (i n : NatI h.zf) (fx : ap f x y) : layer X f n.val i.val x ↔
    i < dig h.zf (apTyped ff.1 fx).2.1 n := by
  have ny := (apTyped ff.1 fx).2
  constructor
  · rintro ⟨_,y',a,fx',ya,ia⟩
    obtain rfl := apUnique ff fx' fx
    rw [apUnique ny.1 ya (digitAt h.zf ny.1 n)] at ia
    exact ia
  · exact fun t => ⟨(apTyped ff.1 fx).1,_,_,fx,digitAt h.zf ny.1 n,t⟩

theorem layerSub {w : NatI h.zf → Money h.zf} {m : NatI h.zf}
    (l : d.law (allY X) L) (p : Layers h X L f n u) (q : Layers h X L g m w)
    (i j : NatI h.zf) (sub : ∀ x, layer X f n.val i.val x → layer X g m.val j.val x) :
    u i ≤ w j := by
  obtain ⟨_,⟨_,ea,ax⟩,mx⟩ := p.value i
  obtain ⟨_,⟨_,eb,by'⟩,my⟩ := q.value j
  exact (matchOrder h mx my).mp
    (lawMono h (allNamed h.zf X) ((zf842 h.zf).fullField X) l ax by'
      (fun t ta => (eb _).mpr (sub t ((ea _).mp ta))))

theorem refineStep {w z : NatI h.zf → Money h.zf} (l : d.law (allY X) L)
    (ff : fn (el X) d.num f) (p : Layers h X L f n u) (s : Sums h.zf u v)
    (q : Layers h X L f n.next w) (t : Sums h.zf w z) :
    approx h n v ≤ approx h n.next z := by
  have : Nonempty M := ⟨d.z⟩
  have shift (i j : NatI h.zf) (ji : j ≤ (i+i).next) : u i ≤ w j := by
    apply layerSub l p q
    intro x e
    obtain ⟨a,⟨na,xa⟩,_⟩ := ff.2 x e.1
    have lt := (layerIff h ff i n xa).mp e
    have le := add_le_add (NN.nextLe lt) (NN.nextLe lt)
    rw [twoNext] at le
    apply (layerIff h ff j n.next xa).mpr
    apply lt_of_le_of_lt ji
    apply lt_of_lt_of_le (NN.nextGt _)
    refine le.trans ?_
    rcases stepBits h na n with eq|eq
    · exact eq.ge
    · exact (NN.nextGt _).le.trans eq.ge
  have tr := trackedReindex h.zf t.tr (fun i => i+i)
    (fun i j => IU842.nsum d.z d.w i i j) (by fm)
    (fun i _ => ⟨fun r => (zf842 h.zf).sumUnique r (NN.add i i),fun e => e.symm ▸ NN.add i i⟩)
  have e := trackBound h.zf (trackedAdd h.zf s.tr s.tr) tr (Dn h n)
    (by rw [s.zero,add_zero,add_zero,t.zero]) (by
      intro i _ ih
      rw [s.next,twoNext,t.next,t.next,add_add_add_comm,add_assoc (z _)]
      exact add_le_add ih (add_le_add (shift i _ (NN.nextGt _).le) (shift i _ le_rfl)))
  unfold approx
  rw [← twiceDiv h (v (Dn h n)) n]
  apply Mass.divMono
  rw [denomStep]
  exact e
end
end IU841.Link
