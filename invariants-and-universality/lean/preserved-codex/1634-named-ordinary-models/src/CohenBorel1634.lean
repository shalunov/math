import CircuitLabels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t O H : ZFSet.{u}} {D : Plain M a b c}
    (v : Levels M l a b c t) (C : Comparison D O H) {G : Set C.full.Conditions}
    (g : Generic C.full G)

include B v g in
theorem comparison_continuum (d : ClosedIn C.graph) :
    PowerSize (extension C.full G) omega b := by
  have k := (v.steps B).2.1
  have r := (k.square B).rank D.add.carrier_mem (k.cohen_size B D.reals)
  apply (bank_iff B.axioms g v.second.1 (C.bank g)).mpr
  exact cohen_index B k D.reals g _ (right_filter B C.ending g)
    (fun _ m _ => d.read B C.ending g D.reals r m)

include B v g in
theorem cohen_borel (d : ClosedIn C.graph) (n : NoCollapse C.full G b) :
    let N := extension C.full G
    ¬ ∃ Y F, Pow N omega Y ∧ UniversalSquare N Y F ∧ BorelSquare N Y F := by
  have inc := stock_in_extension C.full g B.axioms.basic
  have u := generic_space B.axioms g
  have k := (v.steps B).2.1
  have w := k.square B
  have s : a ⊆ b := fun _ t => w.inf.1.1.1 _ k.next.1 _ t
  have vm := B.space.prod k.mem B.nat
  have r := w.rank D.add.carrier_mem (k.cohen_size B D.reals)
  have x := w.rank vm (w.mul B k.mem B.nat (B.idBound k.mem) (w.omega_le B))
  obtain ⟨F,fm,f⟩ := signal_index B k
  obtain ⟨Z,m,p,size⟩ := comparison_continuum B v C g d
  dsimp only
  rintro ⟨Y,T,y,h,z⟩
  have eq : Y = Z := by
    apply ZFSet.ext
    intro x
    rw [y.2]
    exact ⟨fun t => (p x t.1).mpr t.2,fun t => ⟨u.down m t,(p x (u.down m t)).mp t⟩⟩
  subst Z
  exact no_circuit B C.ending D.reals d x r g k (v.steps B).1 n fm f C.read
    (circuit_from_decoder u (inc k.mem) (inc v.first.1) s (inc vm) (inc fm)
      (C.read.2.2 g).1 (inc B.nat) y size h (z.2.2 _ omega_zero))

end IU1634.Internal
