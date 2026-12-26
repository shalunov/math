import IU841Runs
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section



open IU842 (allY)
variable {f g s X L m a : M}

variable {h : d.ZF} {u v w : NatI h → Money h}

structure Sums (h : d.ZF) (u v : NatI h → Money h) : Prop where
  tr : tracked h v
  zero : v 0 = 0
  next : ∀ i, v i.next = v i + u i

theorem sumsExist (h : d.ZF) (tu : tracked h u) : ∃ v, Sums h u v := by
  have z := zf842 h
  obtain ⟨f,ff,ef⟩ := tu
  obtain ⟨g,fg,eg⟩ := sumTrace h ff
  let v (i : NatI h) := IU842.mass z g i.val
  have ev (i : NatI h) : ap g i.val (v i).val := by
    unfold v IU842.mass
    obtain ⟨a,ia⟩ := fg.val i.nat
    have ex : ∃ b : Money h, IU842.G g i.val b.val := ⟨⟨a,(fg.typed ia).2⟩,ia⟩
    simp only [dite_eq_left ex]
    exact ex.choose_spec
  refine ⟨v,⟨g,fg,ev⟩,?_,?_⟩
  · obtain ⟨s,rs⟩ := start h f
    obtain ⟨k,sk,fs,sz,_⟩ := rs
    exact Mass.ext (fg.unique (ev 0) ((eg _ _).mpr ⟨(0 : NatI h).nat,s,
      ⟨k,sk,fs,sz,by intro _ x; exact (z.empty _ x).elim⟩,sz⟩) (0 : NatI h).nat)
  · intro i
    obtain ⟨_,s,rs,si⟩ := (eg _ _).mp (ev i)
    obtain ⟨t,rt,st⟩ := extendRun h ff i.nat i.step rs
    have cp := rt
    obtain ⟨k,sk,ft,_,bt⟩ := cp
    obtain ⟨j,a,b,c,sj,ia,jb,ic,p⟩ := bt _ (NN.nextGt i)
    have e := h.unique sj i.step
    subst j
    rw [apUnique (fn842.mp ft) ia (IU842.G.liftSub st si),ff.unique ic (ef i) i.nat] at p
    exact Mass.ext ((fg.unique (ev i.next) ((eg _ _).mpr ⟨i.next.nat,t,rt,jb⟩)
      i.next.nat).trans (z.plusUnique p (Mass.sum _ _)))

theorem trackedAdd (h : d.ZF) (tu : tracked h u) (tv : tracked h v) :
    tracked h (fun i => u i + v i) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h
  obtain ⟨a,fa,ea⟩ := tu
  obtain ⟨b,fb,eb⟩ := tv
  let R (i c : M) := ∃ x y, IU842.G a i x ∧ IU842.G b i y ∧ IU842.plus d.z d.w x y c
  have val (i : NatI h) : R i.val (u i + v i).val := ⟨_,_,ea i,eb i,Mass.sum _ _⟩
  obtain ⟨f,hf,ef⟩ := z.assign d.w R (by fm) (IU842.cut d.z d.w) (by
    intro i ni
    let j : NatI h := ⟨i,ni⟩
    refine ⟨_,val j,?_⟩
    rintro t ⟨x,y,ix,iy,p⟩
    rw [fa.unique ix (ea j) ni,fb.unique iy (eb j) ni] at p
    exact z.plusUnique p (Mass.sum _ _))
    (fun _ _ _ ⟨_,_,_,_,p⟩ => p.1)
  exact ⟨f,hf,fun i => (ef _ _).mpr ⟨i.nat,val i⟩⟩

theorem trackedConst (h : d.ZF) (a : Money h) : tracked h (fun _ => a) := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨f,ff,ef⟩ := (zf842 h).assign d.w (fun _ x => x = a.val) (by fm)
    (IU842.cut d.z d.w) (fun _ _ => ⟨_,rfl,fun _ t => t⟩) (fun _ _ _ e => e.symm ▸ a.ok)
  exact ⟨f,ff,fun i => (ef _ _).mpr ⟨i.nat,rfl⟩⟩

theorem trackBound (h : d.ZF) (tu : tracked h u) (tv : tracked h v) (n : NatI h)
    (zero : u 0 ≤ v 0)
    (step : ∀ i, i < n → u i ≤ v i → u i.next ≤ v i.next) : u n ≤ v n := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨a,fa,ea⟩ := tu
  obtain ⟨b,fb,eb⟩ := tv
  let R (i : M) := IU842.sub i n.val → ∀ x y, IU842.G a i x → IU842.G b i y → IU842.sub x y
  have eq (i : NatI h) : (i ≤ n → u i ≤ v i) ↔ R i.val := by
    constructor
    · intro e le x y ax by'
      rw [fa.unique ax (ea i) i.nat,fb.unique by' (eb i) i.nat]
      exact e le
    · exact fun t le => t le _ _ (ea i) (eb i)
  refine internalInd h (fun i => i ≤ n → u i ≤ v i) R (by fm) eq (fun _ => zero) ?_ n le_rfl
  intro i ih le
  have lt := lt_of_lt_of_le (NN.nextGt i) le
  exact step i lt (ih lt.le)

theorem Sums.mono (s : Sums h u v) : Monotone v := fun i j ij =>
  trackedTail h s.tr i (fun k _ => by rw [s.next]; exact le_add_of_nonneg_right (Mass.nn _)) j ij

theorem sumLe {u' v' : NatI h → Money h} (s : Sums h u v) (t : Sums h u' v')
    (n : NatI h) (le : ∀ i, i < n → u i ≤ u' i) : v n ≤ v' n :=
  trackBound h s.tr t.tr n (by rw [s.zero,t.zero]) (fun i hi e => by
    rw [s.next,t.next]; exact add_le_add e (le i hi))
end
end IU841.Link
