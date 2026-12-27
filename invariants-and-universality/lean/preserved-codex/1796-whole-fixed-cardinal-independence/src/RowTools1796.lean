import VertexCopies1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A B n f a : M.obj}

theorem append_row (m : M.Map f n A) (v : M.mem a A) :
    ∃ g, M.Map g (M.succ n) A ∧ M.app g n = a ∧
      ∀ x, M.mem x n → M.app g x = M.app f x := by
  obtain ⟨r,h⟩ := M.relate (M.succ n) A (push n (push a (M.env f)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ M.atPair (s 4) (s 0) (s 1)) (by sets16410)
  change M.Rel (M.succ n) A r (fun x y => (x = n ∧ y = a) ∨ M.atPair f x y) at h
  obtain ⟨g,k,e⟩ := ZFCModel.select h (fun x hx => by
    rcases (M.mem_succ _ _).mp hx with u|rfl
    · exact ⟨_,(m.2 _ u).1,.inr (m.2 _ u).2⟩
    exact ⟨_,v,.inl ⟨rfl,rfl⟩⟩)
  refine ⟨g,k,?_,?_⟩
  · rcases e n ((M.mem_succ _ _).mpr (.inr rfl)) with q|q
    · exact q.2
    exact (not_self _ _ (pair_domain m q).1).elim
  intro x hx
  rcases e x ((M.mem_succ _ _).mpr (.inl hx)) with ⟨rfl,_⟩|q
  · exact (not_self _ _ hx).elim
  exact (map_at m q).symm

theorem range_map (m : M.Map f A B) :
    ∃ Z, M.AtMost Z A ∧ ∀ y, M.mem y Z ↔ ∃ x, M.mem x A ∧ M.app f x = y := by
  obtain ⟨Z,h⟩ := M.cut B (M.env f) (fun s => ∃ x, M.atPair (s 1) x (s 0)) (by sets16410)
  change ∀ y, M.mem y Z ↔ M.mem y B ∧ ∃ x, M.atPair f x y at h
  refine ⟨Z,?_,?_⟩
  · obtain ⟨r,v⟩ := M.relate Z A (M.env f) (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
    change M.Rel Z A r (fun y x => M.atPair f x y) at v
    apply disjoint_codes v
    · intro y hy
      obtain ⟨_,x,p⟩ := (h _).mp hy
      exact ⟨_,(pair_domain m p).1,p⟩
    exact fun _ _ _ _ _ _ u v => (map_at m u).symm.trans (map_at m v)
  intro y
  constructor
  · intro hy
    obtain ⟨_,x,p⟩ := (h _).mp hy
    exact ⟨_,(pair_domain m p).1,map_at m p⟩
  · rintro ⟨x,hx,rfl⟩
    exact (h _).mpr ⟨(m.2 _ hx).1,_,(m.2 _ hx).2⟩

def StepRow (M : ZFCModel.{0}) (n L J p w : M.obj) :=
  ∃ e y r b t c u l q,
    p = M.ordered e y ∧ e = M.ordered r b ∧ w = M.ordered t c ∧
    M.atPair y e u ∧ (b = c ∨ M.mem b c) ∧ (u = c ∨ M.mem u c) ∧
    M.atPair L y l ∧ M.atPair J e q ∧ M.atPair t n q ∧
    ∀ i x z, M.atPair r i x → M.atPair l x z → M.atPair t i z

theorem step_formula (M : ZFCModel.{0}) (n l j p w : Nat) :
    M.D (fun s => StepRow M (s n) (s l) (s j) (s p) (s w)) := by
  unfold StepRow
  sets16410

theorem ord_max {x y : M.obj} (hx : M.mem x M.omegaOne) (hy : M.mem y M.omegaOne) :
    ∃ b, M.mem b M.omegaOne ∧ (x = b ∨ M.mem x b) ∧ (y = b ∨ M.mem y b) := by
  rcases M.laws.omegaOne_spec.1.1.2.2 x y hx hy with e|e|e
  · exact ⟨_,hy,.inl e,.inl rfl⟩
  · exact ⟨_,hy,.inr e,.inl rfl⟩
  · exact ⟨_,hx,.inl rfl,.inr e⟩

end IU1796.Lower
