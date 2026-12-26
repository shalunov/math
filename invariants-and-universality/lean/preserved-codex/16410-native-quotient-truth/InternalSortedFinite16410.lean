import SINStrictCard16410
import InternalOrder16410

/-! Internal finite ordered rosters via actual predecessor cardinalities. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

namespace IU16410.CentralPool.FiniteAxes
open ZFCModel
open SINMetric (StrictCard strict_card_from_omission)
variable {M : ZFCModel.{0}}

private theorem finite_strict {A B a b : M.obj} (ha : M.mem a M.omega)
    (hb : M.mem b M.omega) (ae : M.Equinum A a) (be : M.Equinum B b)
    (h : StrictCard M A B) : M.mem a b := by
  rcases M.omega_ord.2.2 _ _ ha hb with e|l|l
  · exact (h.2 (ZFCModel.trans (e.symm ▸ small_of_equinum be) (sym_bound ae))).elim
  · exact l
  · exact (h.2 (ZFCModel.trans (small_of_equinum be)
      (ZFCModel.trans (sub_bound (M.omega_ord.2.1 _ ha _ l)) (sym_bound ae)))).elim

private def Predecessors (M : ZFCModel.{0}) (A r x P : M.obj) : Prop :=
  ∀ y, M.mem y P ↔ M.mem y A ∧ M.atPair r y x

private theorem dPredecessors (M : ZFCModel.{0}) (a r x p : Nat) :
    M.D (fun s => Predecessors M (s a) (s r) (s x) (s p)) := by
  unfold Predecessors
  sets16410

private theorem predecessor_sub {A r x P : M.obj} (h : Predecessors M A r x P) :
    M.sub P A := fun y hy => ((h y).mp hy).1

/-- The increasing enumeration of an actual finite subset of an internal
strict linear order is a coded bijection, including for nonstandard lengths. -/
theorem finite_sorted {A r n : M.obj} (hn : M.mem n M.omega) (equiv : M.Equinum A n)
    (w : M.WellOrder A r)
    (tr : ∀ x y z, M.mem x A → M.mem y A → M.mem z A →
      M.atPair r x y → M.atPair r y z → M.atPair r x z) :
    ∃ f, M.Map f A n ∧ M.InjOn f A ∧ M.Onto f A n ∧
      ∀ x y, M.mem x A → M.mem y A → (M.atPair r x y ↔ M.mem (M.app f x) (M.app f y)) := by
  have fin : FiniteSet M A := ⟨n,hn,equiv⟩
  obtain ⟨R,hR⟩ := M.relate A n (push A (M.env r))
    (fun s => ∃ P, Predecessors M (s 2) (s 3) (s 0) P ∧ M.Equinum P (s 1))
    (by apply D.some; apply D.both; apply dPredecessors; apply D.equi)
  change M.Rel A n R (fun x i => ∃ P, Predecessors M A r x P ∧ M.Equinum P i) at hR
  obtain ⟨f,fm,read⟩ := select hR (fun x hx => by
    obtain ⟨P,hp⟩ := M.cut A (push r (M.env x))
      (fun s => M.atPair (s 1) (s 0) (s 2)) (by sets16410)
    change Predecessors M A r x P at hp
    have ps := predecessor_sub hp
    obtain ⟨i,hi,ie⟩ := finite_sub ps fin
    have less := strict_card_from_omission fin ps hx
      (fun xP => w.irr x hx ((hp _).mp xP).2) (M.refl_bound P)
    exact ⟨i,finite_strict hi hn ie equiv less,P,hp,ie⟩)
  have mono (x y) (hx : M.mem x A) (hy : M.mem y A) (e : M.atPair r x y) :
      M.mem (M.app f x) (M.app f y) := by
    obtain ⟨P,hp,ep⟩ := read x hx
    obtain ⟨Q,hq,eq⟩ := read y hy
    have pq : M.sub P Q := fun z hz => (hq z).mpr
      ⟨predecessor_sub hp z hz,tr z x y (predecessor_sub hp z hz) hx hy ((hp z).mp hz).2 e⟩
    have fy := M.omega_ord.1 _ hn _ (fm.2 _ hy).1
    have fx := M.omega_ord.1 _ hn _ (fm.2 _ hx).1
    exact finite_strict fx fy ep eq
      (strict_card_from_omission ⟨_,fy,eq⟩ pq ((hq x).mpr ⟨hx,e⟩)
        (fun a => w.irr x hx ((hp x).mp a).2) (M.refl_bound P))
  have fi : M.InjOn f A := by
    intro x y hx hy e
    rcases w.trich x y hx hy with q|q|q
    · exact q
    · exact (not_self M _ (e ▸ mono x y hx hy q)).elim
    · exact (not_self M _ (e ▸ mono y x hy hx q)).elim
  have fo : M.Onto f A n := by
    intro i hi
    apply Classical.byContradiction
    intro no
    obtain ⟨D,hd⟩ := M.cut n (M.env i) (fun s => s 0 ≠ s 1) (by sets16410)
    have sub : M.sub D n := fun z hz => ((hd z).mp hz).1
    have nd : ¬M.mem i D := fun p => ((hd _).mp p).2 rfl
    have ff : M.Map f A D :=
      ⟨fm.1,fun x hx => ⟨(hd _).mpr ⟨(fm.2 _ hx).1,fun e => no ⟨x,hx,e⟩⟩,(fm.2 _ hx).2⟩⟩
    have lt := strict_card_from_omission ⟨n,hn,antisymm (M.refl_bound n) (M.refl_bound n)⟩
      sub hi nd ⟨f,ff,fi⟩
    exact lt.2 (sym_bound equiv)
  refine ⟨f,fm,fi,fo,fun x y hx hy => ⟨mono x y hx hy,?_⟩⟩
  intro p
  rcases w.trich x y hx hy with e|e|e
  · subst y
    exact (not_self M _ p).elim
  · exact e
  · exact (not_self M _ (M.omega_ord.2.1 _ (M.omega_ord.1 _ hn _ (fm.2 _ hy).1)
      _ p _ (mono y x hy hx e))).elim

end IU16410.CentralPool.FiniteAxes

#print axioms IU16410.CentralPool.FiniteAxes.finite_sorted
