import TripleTruth1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V B H : M.obj}

theorem Counted.combine (b : Counted M V B) (h : Counted M V H) :
    ∃ E, Counted M V E ∧ M.sub B E ∧ M.sub H E := by
  obtain ⟨E,e⟩ := M.cut (M.power V) (push B (M.env H))
    (fun a => M.mem (a 0) (a 1) ∨ M.mem (a 0) (a 2)) (by sets16410)
  change ∀ x, M.mem x E ↔ M.mem x (M.power V) ∧ (M.mem x B ∨ M.mem x H) at e
  refine ⟨E,⟨fun _ p => ((e _).mp p).1,?_⟩,fun _ p => (e _).mpr ⟨b.1 _ p,.inl p⟩,
    fun _ p => (e _).mpr ⟨h.1 _ p,.inr p⟩⟩
  obtain ⟨R,c⟩ := M.relate M.omega E (push M.empty (push B (M.env H)))
    (fun s => (s 0 = s 2 → M.mem (s 1) (s 3)) ∧ (s 0 ≠ s 2 → M.mem (s 1) (s 4)))
    (by sets16410)
  change M.Rel M.omega E R (fun i x => (i = M.empty → M.mem x B) ∧
    (i ≠ M.empty → M.mem x H)) at c
  apply cover_bound (r := R) ⟨M.omega_card,.inl rfl⟩ (M.refl_bound M.omega)
  · intro x hx
    have o := M.laws.infinity.1.1
    rcases ((e _).mp hx).2 with p|p
    · exact ⟨_,o,(c.2 _ _ o hx).mpr ⟨fun _ => p,fun n => (n rfl).elim⟩⟩
    · have a := M.laws.infinity.1.2 _ o
      exact ⟨_,a,(c.2 _ _ a hx).mpr ⟨fun n => (M.succ_ne _ n).elim,fun _ => p⟩⟩
  · intro i _ D d
    by_cases a : i = M.empty
    · exact ZFCModel.trans (sub_bound (fun _ p =>
        ((domain_rel c _ _).mp ((d _).mp p).2).2.2.1 a)) b.2
    · exact ZFCModel.trans (sub_bound (fun _ p =>
        ((domain_rel c _ _).mp ((d _).mp p).2).2.2.2 a)) h.2

variable (G : GroupCode M) (d : M.obj)

def Controls (a : M.obj) (q r : Radius M) :=
  ∀ x, M.mem x G.carrier → r.small d G.id x → q.small d G.id (turn G a x)

def ControlAtoms (V B : M.obj) :=
  ∀ q r : Radius M, Defines M B V (fun x => Controls G d (M.app x M.empty) q r)

def ControlSet (M : ZFCModel.{0}) (X e m i d V O p C : M.obj) :=
  ∃ u v, p = M.ordered u v ∧
    ∀ x, M.mem x C ↔ M.mem x V ∧ ∀ a, M.atPair x O a → Control M X e m i d a u v

theorem controls_counted (v : ∀ x, M.mem x V ↔ M.Map x M.omega G.carrier) :
    ∃ B, Counted M V B ∧ ControlAtoms G d V B := by
  obtain ⟨Q,q,t⟩ := fractions M
  obtain ⟨P,p⟩ := M.cartesian Q Q
  let cs := ControlSet M G.carrier G.id G.mul G.inv d V M.empty
  obtain ⟨R,h⟩ := M.relate P (M.power V)
    (push G.carrier (push G.id (push G.mul (push G.inv (push d (push V (M.env M.empty)))))))
    (fun s => ControlSet M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by unfold ControlSet Control Mult Test; sets16410)
  change M.Rel P (M.power V) R cs at h
  obtain ⟨B,b⟩ := M.cut (M.power V) (M.env R)
    (fun s => ∃ u, M.atPair (s 1) u (s 0)) (by sets16410)
  change ∀ C, M.mem C B ↔ M.mem C (M.power V) ∧ ∃ u, M.atPair R u C at b
  refine ⟨B,⟨fun _ a => ((b _).mp a).1,?_⟩,?_⟩
  · obtain ⟨T,j⟩ := M.relate B P (M.env R)
      (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
    change M.Rel B P T (fun C a => M.atPair R a C) at j
    refine ZFCModel.trans (disjoint_codes j ?_ ?_) (prod_size ⟨M.omega_card,.inl rfl⟩ p t t)
    · intro C hc
      obtain ⟨a,u⟩ := ((b _).mp hc).2
      exact ⟨a,((domain_rel h _ _).mp u).1,u⟩
    · intro C D a _ _ _ y z
      obtain ⟨_,_,rfl,l⟩ := ((domain_rel h _ _).mp y).2.2
      obtain ⟨_,_,k,n⟩ := ((domain_rel h _ _).mp z).2.2
      obtain ⟨rfl,rfl⟩ := ordered_inj k
      exact M.laws.ext _ _ (fun x => (l x).trans (n x).symm)
  · intro u r
    obtain ⟨C,c⟩ := M.cut V
      (push M.empty (push G.carrier (push G.id (push G.mul (push G.inv
        (push d (push (frac u) (M.env (frac r)))))))))
      (fun s => ∀ a, M.atPair (s 0) (s 1) a →
        Control M (s 2) (s 3) (s 4) (s 5) (s 6) a (s 7) (s 8))
      (by unfold Control Mult Test; sets16410)
    change ∀ x, M.mem x C ↔ M.mem x V ∧ ∀ a, M.atPair x M.empty a →
      Control M G.carrier G.id G.mul G.inv d a (frac u) (frac r) at c
    have s := (M.laws.power_spec _ _).mpr (show M.sub C V from fun _ a => ((c _).mp a).1)
    have key := prod_hit p (q.has u) (q.has r)
    refine ⟨C,(b _).mpr ⟨s,_,(h.2 _ _ key s).mpr ⟨_,_,rfl,c⟩⟩,
      fun x => (c _).trans (and_congr_right fun hx => ?_)⟩
    have m := (v _).mp hx
    have ha := m.2 _ M.laws.infinity.1.1
    refine ⟨fun y => (control_iff G ha.1 u r).mp (y _ ha.2),?_⟩
    intro y a z
    rw [← map_at m z]
    exact (control_iff G ha.1 u r).mpr y

end IU1796.History
