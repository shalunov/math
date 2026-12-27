import IU631ASection
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


def score (M : Model.{u}) (J T : M.obj) :=
  asN M (pick M.empty (fun i => M.mem i (snd M (read M J T))))

theorem scoreV {a : Γ → M.obj} (J : M.obj) (d : V C a) :
    Num C (fun p => score M J (a p)) := by
  unfold score
  apply Num.norm
  apply V.pick (V.const _)
  exact V.mem (by fo) (sndDef (by fo))

theorem scoreAt {J q : M.obj} (j : graph M.mem J (triple M.mem (quot M))
    (product M.mem (quot M) (cantor M)))
    (h : app M.mem J T (M.ordered q (M.pair n.v n.v))) : score M J T = n := by
  unfold score
  rw [read_spec j h,sndOp]
  have e : pick M.empty (fun i => M.mem i (M.pair n.v n.v)) = n.v :=
    pick_spec (p:=fun i => M.mem i (M.pair n.v n.v)) ((M.pair_spec _ _ _).mpr (.inl rfl))
      (fun _ b => ((M.pair_spec _ _ _).mp b).elim id id)
  rw [e,asN_v]

def Pool (M : Model.{u}) (X a b c : M.obj) := M.mem c X ∨ c = a ∨ c = b

theorem collect {a b : M.obj} (s : Size k A X) (p : M.obj → N M → Prop)
    (d : ∀ {Γ : Type u} {C : Ctx M Γ} {x : Γ → M.obj} {i : Γ → N M},
      V C x → Num C i → D C (fun t => p (x t) (i t)))
    (h : ∀ x, ∃ m, ∀ i, p x i → i < m) :
    ∃ m, ∀ x, Pool M X a b x → ∀ i, p x i → i < m := by
  obtain ⟨g,_,_,o⟩ := Equinumerous.reads s.2
  have l : ∃ m, ∀ x, M.mem x k.v → ∀ i, p (read M g x) i → i < m := by
    apply D.ind (r:=fun n => ∃ m, ∀ x, M.mem x n.v → ∀ i, p (read M g x) i → i < m) _ _ _ k
    · repeat' first | with_reducible apply d | fo1
    · exact ⟨0,fun x hx => (M.empty_spec x hx).elim⟩
    intro n ih
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := h (read M g n.v)
    refine ⟨plus u v,?_⟩
    intro x hx i hi
    rcases (mem_succ M _ _).mp hx with t|rfl
    · exact tll (hu _ t _ hi) (leP _ _)
    · exact tll (hv _ hi) (leQ _ _)
  obtain ⟨m,hm⟩ := l
  obtain ⟨u,hu⟩ := h a
  obtain ⟨v,hv⟩ := h b
  refine ⟨plus m (plus u v),?_⟩
  intro x hx i hi
  rcases hx with e|rfl|rfl
  · obtain ⟨z,hz,rfl⟩ := o _ e
    exact tll (hm _ hz _ hi) (leP _ _)
  · exact tll (hu _ hi) (ll (leP _ _) (leQ _ _))
  · exact tll (hv _ hi) (ll (leQ _ _) (leQ _ _))

def Covers (M : Model.{u}) (J X a b : M.obj) (m : N M) :=
  ∀ x, Pool M X a b x → ∀ y, Pool M X a b y → ∀ z, Pool M X a b z →
    score M J (IU631FO.triple M x y z) < m

def cap (M : Model.{u}) (J X a b : M.obj) := IU631FO.least (Covers M J X a b)

macro "cap_def" : tactic => `(tactic| repeat' first | with_reducible apply scoreV | with_reducible apply threeV | fo1)

theorem capV {x y : Γ → M.obj} (J X : M.obj) (d : V C x) (e : V C y) :
    Num C (fun t => cap M J X (x t) (y t)) := by
  unfold cap
  apply IU631FO.leastNum
  unfold Covers Pool
  cap_def

theorem coverCap (s : Size k A X) (J a b : M.obj) : Covers M J X a b (cap M J X a b) := by
  apply IU631FO.leastSpec
  · unfold Covers Pool; cap_def
  have u := collect (a:=a) (b:=b) s (fun x i =>
    ∃ y, Pool M X a b y ∧ ∃ z, Pool M X a b z ∧ i = score M J (IU631FO.triple M x y z))
    (by intro Γ C x i d e; unfold Pool; cap_def) (by
      intro x
      obtain ⟨m,h⟩ := collect (a:=a) (b:=b) s (fun y i =>
        ∃ z, Pool M X a b z ∧ i = score M J (IU631FO.triple M x y z))
        (by intro Γ C y i d e; unfold Pool; cap_def) (by
          intro y
          obtain ⟨m,h⟩ := collect (a:=a) (b:=b) s (fun z i =>
            i = score M J (IU631FO.triple M x y z))
            (by intro Γ C z i d e; cap_def) (fun z =>
              ⟨S (score M J (IU631FO.triple M x y z)),fun i hi => by rw [hi]; exact next _⟩)
          refine ⟨m,?_⟩
          rintro i ⟨z,hz,hi⟩
          exact h _ hz _ hi)
      refine ⟨m,?_⟩
      rintro i ⟨y,hy,hi⟩
      exact h _ hy _ hi)
  obtain ⟨m,h⟩ := u
  exact ⟨m,fun x hx y hy z hz => h _ hx _ ⟨y,hy,z,hz,rfl⟩⟩

theorem ltCap {a b J : M.obj} (s : Size k A X) (h : triple M.mem U T)
    (sub : ∀ t, M.mem t T → Pool M X a b t) : score M J T < cap M J X a b := by
  obtain ⟨_,x,y,z,_,_,_,e⟩ := h
  have w : T = IU631FO.triple M x y z :=
    M.ext _ _ (fun l => (e l).trans (IU631FO.tripleMem M x y z l).symm)
  rw [w]
  exact coverCap s J a b x (sub x ((e _).mpr (.inl rfl)))
    y (sub y ((e _).mpr (.inr (.inl rfl)))) z (sub z ((e _).mpr (.inr (.inr rfl))))

end IU631Arbitrary
