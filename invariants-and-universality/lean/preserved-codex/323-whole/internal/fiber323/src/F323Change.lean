import F323Upper
open IU16410 IU823FO Classical CE321
noncomputable section
namespace Fiber323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k : Γ → M.obj} {a b c x y z n w v e S U i t R B d₀ : M.obj}
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000


def change (M : Model.{u}) (n w B a : M.obj) :=
  graph M n fun i => if M.mem i B then un M (read M w i) a
    else cut M (read M w i) fun x => ¬ M.mem x a

theorem dchange (n w B : M.obj) (d : V A f) :
    V A (fun x => change M n w B (f x)) := by unfold change; qo

theorem changed (hi : M.mem i n) (w B a : M.obj) :
    read M (change M n w B a) i =
    if M.mem i B then un M (read M w i) a else cut M (read M w i) fun x => ¬ M.mem x a :=
  read_graph (p:=fun i => if M.mem i B then un M (read M w i) a
    else cut M (read M w i) fun x => ¬ M.mem x a) (by qo) hi

theorem changeTuple (p : Tuple M n w) (B : M.obj) (c : IU323.Small M a) :
    Tuple M n (change M n w B a) := by
  refine ⟨graph_canon _ (by qo),?_⟩
  intro i hi
  have l := listed.mp (p.2 i hi)
  rw [changed hi]; split
  · exact listed.mpr (l.un c)
  · apply listed.mpr
    have sub : M.sub (cut M (read M w i) fun x => ¬ M.mem x a) (read M w i) := by
      intro z hz; rw [mem_cut _ (by qo)] at hz; exact hz.1
    exact ⟨subtrans sub l.1,l.2.sub sub⟩

theorem colOff (h : ¬ M.mem x a) (n w B : M.obj) :
    col M n (change M n w B a) x = col M n w x := by
  apply M.ext; intro i
  rw [mem_col,mem_col]
  apply and_congr_right; intro hi
  rw [changed hi]; split
  · rw [mem_un]; exact or_iff_left h
  · rw [mem_cut _ (by qo)]; exact and_iff_left h

theorem colOn (h : M.mem x a) (k : M.sub B n) (w : M.obj) :
    col M n (change M n w B a) x = B := by
  apply M.ext; intro i; rw [mem_col]
  constructor
  · rintro ⟨hi,hx⟩
    rw [changed hi] at hx
    by_contra l
    rw [ite_eq_right l,mem_cut _ (by qo)] at hx
    exact hx.2 h
  · intro hi; refine ⟨k _ hi,?_⟩
    rw [changed (k _ hi),ite_eq_left hi,mem_un]; exact .inr h

def Reserve (M : Model.{u}) (n w a : M.obj) :=
  ∀ x, M.sub x M.omega → col M n w x ≠ M.empty →
    ∃ y, M.sub y M.omega ∧ ¬ M.mem y a ∧ col M n w y = col M n w x

theorem reserveSub (h : Reserve M n w a) (s : M.sub b a) : Reserve M n w b := by
  intro x hx k
  obtain ⟨y,hy,t,r⟩ := h x hx k
  exact ⟨y,hy,fun u => t (s _ u),r⟩

theorem shapeEq (p : M.mem B (shape M n w)) (t : Reserve M n w a) :
    shape M n (change M n w B a) = shape M n w := by
  have l := in_shape (M:=M) n w
  have r := in_shape (M:=M) n (change M n w B a)
  apply subeq
  · intro x hx
    apply ((mem_shape _ _ _).mp hx).2
    refine ⟨l.1,l.2.1,l.2.2.1,?_⟩
    intro z hz
    by_cases h : M.mem z a
    · rw [colOn h ((mem_shape _ _ _).mp p).1]; exact p
    · rw [colOff h]; exact l.2.2.2 z hz
  intro x hx
  apply ((mem_shape _ _ _).mp hx).2
  refine ⟨r.1,r.2.1,r.2.2.1,?_⟩
  intro z hz
  by_cases h : col M n w z = M.empty
  · rw [h]; exact r.1
  obtain ⟨y,hy,off,k⟩ := t z hz h
  rw [← k,← colOff off n w B]
  exact r.2.2.2 y hy

theorem sameRow {j : M.obj} (p : Valid M n w) (t : Reserve M n w (un M a b))
    (hi : M.mem i n) (hj : M.mem j n)
    (e : read M (change M n w B a) i = read M (change M n w B b) j) : i = j := by
  apply p.2 _ _ hi hj
  apply M.ext; intro x
  by_cases hx : M.mem x (supp M n w)
  · have hr : M.sub x M.omega := by
      obtain ⟨k,hk,hx'⟩ := inSupp.mp hx
      exact (M.power_spec _ _).mp ((p.1.2 k hk).1 _ hx')
    obtain ⟨y,_,no,k⟩ := t _ hr (occupied.mp hx)
    have f : ¬ M.mem y a := fun g => no ((mem_un _ _ _).mpr (.inl g))
    have g : ¬ M.mem y b := fun h => no ((mem_un _ _ _).mpr (.inr h))
    have d (w z i : M.obj) (hi : M.mem i n) : M.mem i (col M n w z) ↔ M.mem z (read M w i) :=
      (mem_col _ _ _ _).trans (and_iff_right hi)
    rw [← d _ _ _ hi,← d _ _ _ hj,← k]
    exact (congrArg (M.mem i) (colOff f n w B).symm).to_iff.trans ((d _ _ _ hi).trans
      ((congrArg (M.mem y) e).to_iff.trans ((d _ _ _ hj).symm.trans
        (congrArg (M.mem j) (colOff g n w B)).to_iff)))
  exact iff_of_false (fun h => hx (inSupp.mpr ⟨_,hi,h⟩)) (fun h => hx (inSupp.mpr ⟨_,hj,h⟩))

theorem changeValid (p : Valid M n w) (B : M.obj) (c : IU323.Small M a)
    (t : Reserve M n w a) : Valid M n (change M n w B a) :=
  ⟨changeTuple p.1 B c,fun _ _ hi hj e =>
    sameRow p (reserveSub t (fun _ h => ((mem_un _ _ _).mp h).elim id id)) hi hj e⟩

theorem changeInj {o : Bool} (p : Valid M n w) (k : M.sub B n)
    (t : Reserve M n w (un M a b)) (d : ∀ x, M.mem x a → col M n w x ≠ B)
    (f : ∀ x, M.mem x b → col M n w x ≠ B)
    (e : repr M o n (change M n w B a) = repr M o n (change M n w B b)) : a = b := by
  have r (x : M.obj) : col M n (change M n w B a) x = col M n (change M n w B b) x := by
    apply M.ext; intro i; rw [mem_col,mem_col]
    apply and_congr_right; intro hi
    obtain ⟨j,hj,l⟩ := matching e hi
    have q := sameRow p t hi hj l
    subst j; rw [l]
  apply M.ext; intro x
  constructor
  · intro hx; by_contra h
    exact d x hx ((colOff h n w B).symm.trans ((r x).symm.trans (colOn hx k w)))
  · intro hx; by_contra h
    exact f x hx ((colOff h n w B).symm.trans ((r x).trans (colOn hx k w)))

end Fiber323
