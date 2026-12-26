import IU323Few
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def Size (M : Model.{u}) (a b : M.obj) :=
  ∃ s, GraphOn M a (read M s) s ∧ Into M a b (read M s) ∧
    ∀ y, M.mem y b → ∃ x, M.mem x a ∧ read M s x = y

theorem bernstein (i : Emb M a b) (j : Emb M b a) : Size M a b := by
  obtain ⟨s,_,fs,js⟩ := i
  obtain ⟨t,_,ft,jt⟩ := j
  let F := read M s
  let G := read M t
  let closed := fun d => (∀ x, M.mem x a → (∀ y, M.mem y b → G y ≠ x) → M.mem x d) ∧
    (∀ x, M.mem x a → M.mem x d → M.mem (G (F x)) d)
  obtain ⟨r,hr⟩ := sep (M:=M) a (p:=fun x => ∀ d, closed d → M.mem x d)
    (by unfold closed F G; fo)
  have step {x : M.obj} (hx : M.mem x r) : M.mem (G (F x)) r := by
    obtain ⟨h,k⟩ := (hr _).mp hx
    exact (hr _).mpr ⟨ft _ (fs _ h),fun d hd => hd.2 _ h (k d hd)⟩
  let inv := fun x => pick M.empty (fun y => M.mem y b ∧ G y = x)
  have rev {y : M.obj} (hy : M.mem y b) : inv (G y) = y :=
    pick_spec (p:=fun z => M.mem z b ∧ G z = G y) ⟨hy,rfl⟩
      (fun _ h => jt _ _ h.1 hy h.2)
  have back {x : M.obj} (hx : M.mem x a) (h : ¬ M.mem x r) :
      M.mem (inv x) b ∧ G (inv x) = x := by
    have e : ∃ y, M.mem y b ∧ G y = x := by
      apply byContradiction; intro ne
      exact h ((hr _).mpr ⟨hx,fun _ hd => hd.1 _ hx (fun y hy k => ne ⟨y,hy,k⟩)⟩)
    obtain ⟨y,hy,rfl⟩ := e
    rw [rev hy]; exact ⟨hy,rfl⟩
  let H := fun x => if M.mem x r then F x else inv x
  obtain ⟨u,hu⟩ := graph (F:=H) a (by
    unfold H F inv G; apply V.ite
    · fo
    · fo
    · apply V.pick (V.const _); fo)
  refine ⟨u,fun z => (hu z).trans (exists_congr fun x => and_congr_right fun hx => ?_),
    ⟨fun x hx => ?_,fun x y hx hy e => ?_⟩,fun y hy => ?_⟩
  · rw [hu.rd hx]
  · rw [hu.rd hx]; unfold H
    split
    · exact fs _ hx
    next h => exact (back hx h).1
  · rw [hu.rd hx,hu.rd hy] at e
    unfold H at e
    split at e <;> split at e
    next => exact js _ _ hx hy e
    next h k => exact (k ((congrArg G e |>.trans (back hy k).2) ▸ step h)).elim
    next h k => exact (h ((congrArg G e.symm |>.trans (back hx h).2) ▸ step k)).elim
    next h k => exact (back hx h).2.symm.trans ((congrArg G e).trans (back hy k).2)
  · by_cases h : M.mem (G y) r
    · have v : ∃ x, M.mem x r ∧ F x = y := by
        apply byContradiction
        intro ne
        obtain ⟨d,hd⟩ := sep (M:=M) r (p:=fun z => z ≠ G y) (by fo)
        have k : closed d := by
          constructor
          · intro x hx nx
            exact (hd _).mpr ⟨(hr _).mpr ⟨hx,fun _ l => l.1 _ hx nx⟩,(nx y hy).symm⟩
          · intro x hx dx
            have xr := ((hd _).mp dx).1
            exact (hd _).mpr ⟨step xr,fun e => ne ⟨_,xr,jt _ _ (fs _ hx) hy e⟩⟩
        exact ((hd _).mp (((hr _).mp h).2 d k)).2 rfl
      obtain ⟨x,hx,rfl⟩ := v
      have e := ((hr _).mp hx).1
      exact ⟨x,e,by rw [hu.rd e]; exact ite_eq_left hx⟩
    · exact ⟨_,ft _ hy,by rw [hu.rd (ft _ hy)]; exact (ite_eq_right h).trans (rev hy)⟩

theorem continuumX (M : Model.{u}) : Emb M (C M) (X M) := by
  have k {x : M.obj} (h : M.mem x (C M)) : Small M (M.pair x x) := by
    have s {z : M.obj} (hz : M.mem z (M.pair x x)) : z = x :=
      ((M.pair_spec _ _ _).mp hz).elim id id
    exact ⟨fun _ hz => (s hz).symm ▸ h,counted (V.const x) fun _ hz => ⟨0,(s hz).symm⟩⟩
  apply emb (vpad ((V.root M).pair (V.root M)))
  refine ⟨fun _ hx => padX (k hx).2,fun x y hx hy e => ?_⟩
  have d := pad_inj (k hx) (k hy) e
  have m : M.mem x (M.pair y y) := d ▸ (M.pair_spec x x x).mpr (.inl rfl)
  exact ((M.pair_spec _ _ _).mp m).elim id id

def Alternatives (M : Model.{u}) (a : M.obj) :=
  (FiniteIn M a ∨ Size M a (C M) ∨ Size M a (X M)) ∧ ¬ (Count M a ∧ ¬ FiniteIn M a)

theorem concludeC (i : Emb M a (C M)) (j : Emb M (C M) a) : Alternatives M a :=
  ⟨.inr (.inl (bernstein i j)),fun h => uncountable M (h.1.pull j)⟩
theorem concludeX (i : Emb M a (X M)) (j : Emb M (X M) a) : Alternatives M a :=
  ⟨.inr (.inr (bernstein i j)),fun h => uncountable M (h.1.pull ((continuumX M).trans j))⟩

end IU323
