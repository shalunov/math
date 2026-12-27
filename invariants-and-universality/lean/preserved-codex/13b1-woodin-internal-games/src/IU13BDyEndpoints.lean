import IU13BDySquare

/-! Both constant tapes and exact endpoints for arbitrary eventually constant tails. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}
variable {K W A C H P Q V U E Y Z : M.obj}

def Ones (M : ZFCModel.{u}) (i x : M.obj) :=
  ∀ j, M.mem j M.omega → M.sub i j → M.mem j x

def Zeros (M : ZFCModel.{u}) (i x : M.obj) :=
  ∀ j, M.mem j M.omega → M.sub i j → ¬ M.mem j x

theorem row_bounds (s : Setup L J F) (w : Path L J F x u)
    (h : Inside M L.order u p) (m : PairAt M u i a b) :
    (Zeros M i x → p = a) ∧ (Ones M i x → p = b) := by
  have hi := (info s w m).1
  have l := s.valid
  have z : ∀ j, M.mem j M.omega → M.sub i j → ∀ c d, PairAt M u j c d →
      (Zeros M i x → c = a) ∧ (Ones M i x → d = b) := by
    have inv : ∀ j, M.mem j M.omega → M.sub i j → ∀ c d, PairAt M u j c d →
        ((∀ k, M.mem k M.omega → M.sub i k → ¬M.mem k x) → c = a) ∧
        ((∀ k, M.mem k M.omega → M.sub i k → M.mem k x) → d = b) := by
      refine M.induct (push i (push u (push M.omega (push x (push a (M.env b))))))
        (fun t => M.sub (t 1) (t 0) → ∀ c d, PairAt M (t 2) (t 0) c d →
          ((∀ k, M.mem k (t 3) → M.sub (t 1) k → ¬M.mem k (t 4)) → c = t 5) ∧
          ((∀ k, M.mem k (t 3) → M.sub (t 1) k → M.mem k (t 4)) → d = t 6))
        (by repeat first | apply def_pairAt | apply D.sub | apply D.equal | apply D.atom |
              apply D.neg | apply D.both | apply D.every | apply D.imp) ?_ ?_
      · intro sub c d k
        have eq : i = M.empty := M.laws.ext _ _ fun y => ⟨sub _,fun v' => (M.laws.empty_spec y v').elim⟩
        subst i
        have b' := unique w k m
        exact ⟨fun _ => b'.1,fun _ => b'.2⟩
      intro j hj ih sub c d k
      by_cases eq : i = M.succ j
      · rw [eq] at m
        have b' := unique w k m
        exact ⟨fun _ => b'.1,fun _ => b'.2⟩
      have low : M.sub i j := by
        rcases M.omega_ord.2.2 _ _ hi hj with rfl|r'|r'
        · exact fun _ y => y
        · exact M.omega_ord.2.1 _ hj _ r'
        · exact (eq (M.laws.ext _ _ fun y =>
            ⟨sub _,sub_succ (ord_mem M.omega_ord hi) r' _⟩)).elim
      obtain ⟨a',b',q'⟩ := exists_row w _ hj
      have old := ih low _ _ q'
      obtain ⟨_,_,_,⟨z,v'⟩|⟨z,v'⟩⟩ := step s w q'
      · obtain ⟨rfl,rfl⟩ := unique w k v'
        exact ⟨fun no => (no _ hj low z).elim,old.2⟩
      · obtain ⟨rfl,rfl⟩ := unique w k v'
        exact ⟨old.1,fun yes => (z (yes _ hj low)).elim⟩
    exact inv
  have loc := location s w h
  constructor
  · intro zero
    apply anti l _ (h _ _ _ m).1
    apply to_left l loc.1 (less l (info s w m).2).1
    intro ap
    obtain ⟨j,c,d,n,r'⟩ := loc.2.2.2.2.1 _ ap
    obtain ⟨k,mk,k',k''⟩ := two_lengths hi (info s w n).1
    obtain ⟨q,v,t'⟩ := exists_row w _ mk
    have q' := (z _ mk k' _ _ t').1 zero
    exact not_back l r' (q' ▸ (shrink_rows s w n t' k'').1)
  · intro one
    apply anti l (h _ _ _ m).2
    apply to_left l (less l (info s w m).2).2 loc.1
    intro pb
    obtain ⟨j,c,d,n,r'⟩ := loc.2.2.2.2.2 _ pb
    obtain ⟨k,mk,k',k''⟩ := two_lengths hi (info s w n).1
    obtain ⟨q,v,t'⟩ := exists_row w _ mk
    have q' := (z _ mk k' _ _ t').2 one
    exact not_back l r' (q' ▸ (shrink_rows s w n t' k'').2)

theorem endpoints (e : Expansion L I J F f) :
    M.app f M.empty = L.z ∧ M.app f M.omega = L.o := by
  have h : real M M.empty := (M.laws.power_spec _ _).mpr (fun _ n => (M.laws.empty_spec _ n).elim)
  obtain ⟨_,w,p'⟩ := e.value _ h
  obtain ⟨_,w',q'⟩ := e.value _ (real_omega M)
  exact ⟨(row_bounds e.setup w p' w.2.1).1 (fun j _ _ => M.laws.empty_spec j),
    (row_bounds e.setup w' q' w'.2.1).2 (fun _ m _ => m)⟩

theorem binary (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sg : Segment M L.X L.order L.z L.o I) (sp : Subspace M I t r)
    (b' : Generated M I r B) (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (c' : Generated M (M.power M.omega) T C) :
    ∃ J F f g, Section L I J F f g ∧ Cont M (M.power M.omega) T I r f ∧
      M.Onto f (M.power M.omega) I ∧ M.app f M.empty = L.z ∧ M.app f M.omega = L.o ∧
      Cont M I B (M.power M.omega) C g ∧
      (∀ y, M.mem y I → M.app f (M.app g y) = y) ∧
      (∀ x, real M x → ¬Eventually M M.omega x → M.app g (M.app f x) = x) ∧
      (∀ x y, real M x → real M y → M.app f x = M.app f y →
        x = y ∨ (Eventually M M.omega x ∧ Eventually M M.omega y)) := by
  obtain ⟨J,F,f,g,e⟩ := construct l sg
  obtain ⟨z,o⟩ := endpoints e.exp
  refine ⟨J,F,f,g,e,continuous e.exp top sp ct,fun y m => ⟨_,(e.map.2 _ m).1,e.right y m⟩,
    z,o,borel_choice e top sp b' ct c',e.right,?_,fun _ _ => fibers e.exp⟩
  intro x hx no
  have m := (e.exp.map.2 _ hx).1
  exact (fibers e.exp (e.map.2 _ m).1 hx (e.right _ m)).resolve_right (fun p' => no p'.2)

end IU13B.ModelBT.Line.Dyad
