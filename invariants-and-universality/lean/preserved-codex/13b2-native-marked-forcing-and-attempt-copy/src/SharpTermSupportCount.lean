import SharpNewMarkedPacket
import CountableFamilies16410
import StemDictionary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {D bnd s f : V.obj}

/-- The exact original support union of an internally countable sequence
of terms is internally countable. Enumerations are selected by the
model's real Choice into a set-sized map space, never externally. -/
theorem sharp_term_chain_support_count
    (ms : V.Map s D (V.power bnd))
    (each : ∀ t, V.mem t D → V.AtMost (V.app s t) V.omega)
    (mf : V.Map f V.omega D) :
    ∃ B, V.sub B bnd ∧ V.AtMost B V.omega ∧
      ∀ i, V.mem i B ↔ ∃ n, V.mem n V.omega ∧ V.mem i (V.app s (V.app f n)) := by
  let support (n i : V.obj) := ∃ t A, V.atPair f n t ∧ V.atPair s t A ∧ V.mem i A
  obtain ⟨B,b⟩ := V.cut bnd (push V.omega (push f (V.env s)))
    (fun w => ∃ n, V.mem n (w 1) ∧ ∃ t A, V.atPair (w 2) n t ∧
      V.atPair (w 3) t A ∧ V.mem (w 0) A) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i bnd ∧ ∃ n, V.mem n V.omega ∧ support n i at b
  have exactB (i : V.obj) : V.mem i B ↔ ∃ n, V.mem n V.omega ∧
      V.mem i (V.app s (V.app f n)) := by
    constructor
    · rintro h
      obtain ⟨_,n,hn,t,A,ft,st,hi⟩ := (b i).mp h
      rw [← map_at ms st, ← map_at mf ft] at hi
      exact ⟨n,hn,hi⟩
    · rintro ⟨n,hn,iA⟩
      have h := ms.2 _ (mf.2 _ hn).1
      exact (b i).mpr ⟨(V.laws.power_spec _ _).mp h.1 _ iA,n,hn,_,_,(mf.2 _ hn).2,h.2,iA⟩
  let pred (n e : V.obj) :=
    ∀ i, V.mem i bnd → (support n i ↔ ∃ j, V.mem j V.omega ∧ V.atPair e j i)
  obtain ⟨E,em⟩ := V.map_space V.omega (V.succ bnd)
  obtain ⟨R,r⟩ := V.relate V.omega E (push bnd (push V.omega (push f (V.env s))))
    (fun w => ∀ i, V.mem i (w 2) →
      ((∃ t A, V.atPair (w 4) (w 0) t ∧ V.atPair (w 5) t A ∧ V.mem i A) ↔
      ∃ j, V.mem j (w 3) ∧ V.atPair (w 1) j i)) (by int16410)
  change V.Rel V.omega E R pred at r
  have support_exact (n i : V.obj) (hn : V.mem n V.omega) :
      support n i ↔ V.mem i (V.app s (V.app f n)) := by
    exact ⟨fun ⟨t,A,ft,st,hi⟩ => (map_at mf ft).symm ▸ (map_at ms st).symm ▸ hi,
      fun h => ⟨_,_,(mf.2 _ hn).2,(ms.2 _ (mf.2 _ hn).1).2,h⟩⟩
  obtain ⟨g,mg,gp⟩ := select r (fun n hn => by
    let A := V.app s (V.app f n)
    have subA : V.sub A bnd := (V.laws.power_spec _ _).mp (ms.2 _ (mf.2 _ hn).1).1
    by_cases has : ∃ x, V.mem x A
    · obtain ⟨f₀,fm,fo⟩ := onto_of_small (each _ (mf.2 _ hn).1) has
      have wide : V.Map f₀ V.omega (V.succ bnd) :=
        ⟨fm.1,fun a ha => ⟨(V.mem_succ _ _).mpr (.inl (subA _ (fm.2 _ ha).1)),(fm.2 _ ha).2⟩⟩
      refine ⟨f₀,(em _).mpr wide,fun i _ => (support_exact _ _ hn).trans ?_⟩
      exact ⟨fun h => by
        obtain ⟨j,hj,e⟩ := fo i h
        exact ⟨j,hj,e ▸ (fm.2 _ hj).2⟩,
        fun ⟨j,_,h⟩ => (pair_domain fm h).2⟩
    · obtain ⟨F,Fm⟩ := V.relate V.omega (V.succ bnd) (V.env bnd)
        (fun w => w 1 = w 2) (by int16410)
      obtain ⟨pm,_⟩ := Fm.map (fun i _ =>
        ⟨bnd,(V.mem_succ _ _).mpr (.inr rfl),rfl,fun _ _ e => e⟩)
      refine ⟨F,(em _).mpr pm,fun i hi => (support_exact _ _ hn).trans ?_⟩
      exact ⟨fun h => (has ⟨i,h⟩).elim,fun ⟨j,hj,e⟩ => by
        have he : i = bnd := (Fm.2 _ _ hj ((V.mem_succ _ _).mpr (.inl hi))).mp e
        exact (not_self (he ▸ hi)).elim⟩)
  obtain ⟨P,pp⟩ := V.cartesian V.omega V.omega
  obtain ⟨π,πm,πj⟩ := V.omega_square pp
  obtain ⟨H,hr⟩ := V.relate P B (V.env g)
    (fun w => ∃ n j a, w 0 = V.ordered n j ∧ V.atPair (w 2) n a ∧ V.atPair a j (w 1))
    (by int16410)
  change V.Rel P B H (fun p i => ∃ n j a, p = V.ordered n j ∧ V.atPair g n a ∧ V.atPair a j i) at hr
  have cover (i : V.obj) (hi : V.mem i B) : ∃ p, V.mem p P ∧ V.atPair H p i := by
    obtain ⟨n,hn,hs⟩ := (exactB i).mp hi
    have ibnd := ((b i).mp hi).1
    obtain ⟨j,hj,e⟩ := (gp n hn i ibnd).mp ((support_exact _ _ hn).mpr hs)
    have hp := (pp _).mpr ⟨n,j,hn,hj,rfl⟩
    exact ⟨_,hp,(hr.2 _ _ hp hi).mpr ⟨n,j,_,rfl,(mg.2 _ hn).2,e⟩⟩
  have unique (p i j : V.obj) (hp : V.mem p P)
      (hi : V.mem i B) (hj : V.mem j B) (a : V.atPair H p i) (b : V.atPair H p j) : i = j := by
    obtain ⟨n,m,z,e,gz,zi⟩ := (hr.2 _ _ hp hi).mp a
    obtain ⟨n',m',z',e',gz',zj⟩ := (hr.2 _ _ hp hj).mp b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans e')
    have same := (map_at mg gz).symm.trans (map_at mg gz')
    subst z'
    have mZ := (em _).mp (pair_domain mg gz).2
    exact (map_at mZ zi).symm.trans (map_at mZ zj)
  obtain ⟨L,lr⟩ := V.relate B P (V.env H)
    (fun w => V.atPair (w 2) (w 1) (w 0)) (by int16410)
  change V.Rel B P L (fun i p => V.atPair H p i) at lr
  obtain ⟨l,lm,lread⟩ := select lr cover
  have inj : V.InjOn l B := by
    intro i j hi hj e
    exact unique _ _ _ (lm.2 _ hi).1 hi hj (lread i hi) (e.symm ▸ lread j hj)
  exact ⟨B,fun i hi => ((b i).mp hi).1,ZFCModel.trans ⟨l,lm,inj⟩ ⟨π,πm,πj⟩,exactB⟩

end IU13B2.Dyadic.InternalTree.Loom
