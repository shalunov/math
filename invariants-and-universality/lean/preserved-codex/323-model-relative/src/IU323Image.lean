import IU323Domain
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}
variable {T : Type} {t : T} {G : CE.System T} {s r : Fin n → M.obj}

variable {o : Bool}
theorem mapPack (F : M.obj → M.obj) (h : pack M o s = pack M o r) :
    pack M o (F ∘ s) = pack M o (F ∘ r) := by
  cases o
  · have sub {s r : Fin n → M.obj} (e : pack M false s = pack M false r) :
        M.sub (pack M false (F ∘ s)) (pack M false (F ∘ r)) := by
      intro z hz
      obtain ⟨i,rfl⟩ := memRan.mp hz
      obtain ⟨j,k⟩ := packEq e i
      exact memRan.mpr ⟨j,congrArg F k.symm⟩
    exact M.ext _ _ fun z => ⟨sub h z,sub h.symm z⟩
  · have e : s = r := by rw [← unpack_pack (M:=M) s,h,unpack_pack]
    rw [e]

def lift (M : Model.{u}) (o : Bool) (n : Nat) (e z : M.obj) :=
  pick M.empty (fun y => ∃ w, pack M o (unpack M n w) = z ∧
    pack M o (read M e ∘ unpack M n w) = y)
theorem vlift (o : Bool) (n : Nat) (e : M.obj) (h : V A f) :
    V A (fun x => lift M o n e (f x)) := by
  unfold lift; apply V.pick (V.const _); apply D.ex
  have v (i : Fin n) := (V.last A.up).rd (V.const (tag M i))
  exact ((vpack o v).eq h.up.up).and
    ((vpack o (fun i => (V.const e).rd (v i))).eq (V.last _).up)

theorem lift_pack (o : Bool) (e : M.obj) (s : Fin n → M.obj) :
    lift M o n e (pack M o s) = pack M o (read M e ∘ s) := by
  unfold lift
  apply pick_spec
  · exact ⟨pack M true s,by rw [unpack_pack]; exact ⟨rfl,rfl⟩⟩
  · rintro z ⟨w,h,rfl⟩; exact mapPack _ h

def copyFiber (M : Model.{u}) (o : Bool) (n : Nat) (e f y : M.obj) :=
  cut M (tuples M o n (X M)) fun z => read M f z = y ∧
    ∃ w, M.mem w (tuples M o n (Xhat M)) ∧ lift M o n e w = z

theorem pointImage {e : M.obj} (h : Into M (Xhat M) (X M) (read M e)) (hs : Point M s) :
    Allowed M (X M) (read M e ∘ s) :=
  ⟨fun i => h.1 _ (memHat.mpr (hs.1 i)),fun i j u =>
    hs.2 (h.2 _ _ (memHat.mpr (hs.1 i)) (memHat.mpr (hs.1 j)) u)⟩

theorem copyFiber_spec {e f y z : M.obj} (h : Into M (Xhat M) (X M) (read M e)) :
    M.mem z (copyFiber M o n e f y) ↔ ∃ s : Fin n → M.obj,
      Point M s ∧ ans M o e f s = y ∧ pack M o (read M e ∘ s) = z := by
  have d : D (base M) (fun z => read M f z = y ∧
      ∃ w, M.mem w (tuples M o n (Xhat M)) ∧ lift M o n e w = z) := by
    apply D.and (by fo); apply D.ex; apply D.and (by fo)
    exact (vlift _ _ _ (V.last _)).eq (V.root _).up
  rw [copyFiber,cut_spec _ d]
  constructor
  · rintro ⟨_,p,w,hw,u⟩
    obtain ⟨s,hs,rfl⟩ := memTuples.mp hw
    rw [lift_pack] at u
    subst z
    exact ⟨s,⟨fun i => memHat.mp (hs.1 i),hs.2⟩,p,rfl⟩
  · rintro ⟨s,hs,p,rfl⟩
    exact ⟨memTuples.mpr ⟨_,pointImage h hs,rfl⟩,p,pack M o s,
      memTuples.mpr ⟨s,⟨fun i => memHat.mpr (hs.1 i),hs.2⟩,rfl⟩,lift_pack _ _ _⟩

theorem transport {F : M.obj → M.obj} (d : V (base M) F)
    (onto : ∀ z, M.mem z b ↔ ∃ x, M.mem x a ∧ F x = z)
    (inj : ∀ x y, M.mem x a → M.mem y a → F x = F y → x = y)
    (h : Alternatives M a) : Alternatives M b := by
  obtain ⟨s,hs⟩ := graph a d
  have i : Emb M a b := emb d ⟨fun _ hx => (onto _).mpr ⟨_,hx,rfl⟩,inj⟩
  let R := fun z => pick M.empty fun x => M.mem x a ∧ read M s x = z
  have r {x : M.obj} (hx : M.mem x a) : R (F x) = x :=
    pick_spec (p:=fun y => M.mem y a ∧ read M s y = F x)
      ⟨hx,hs.rd hx⟩ (fun y hy => inj _ _ hy.1 hx ((hs.rd hy.1).symm.trans hy.2))
  have j : Emb M b a := by
    apply emb (F:=R) (by unfold R; apply V.pick (V.const _); fo)
    constructor
    · intro z hz; obtain ⟨x,hx,rfl⟩ := (onto _).mp hz; rwa [r hx]
    · intro z w hz hw e
      obtain ⟨x,hx,rfl⟩ := (onto _).mp hz
      obtain ⟨y,hy,rfl⟩ := (onto _).mp hw
      rw [r hx,r hy] at e
      exact congrArg _ e
  rcases h.1 with k|⟨s,gr,u,v⟩|⟨s,gr,u,v⟩
  · have q : FiniteIn M b := by
      apply Few.image (F:=read M s) (fun d => (V.const _).rd d)
        (show Few M (fun x => M.mem x a) from k)
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (onto _).mp hz
      exact ⟨x,hx,hs.rd hx⟩
    exact ⟨.inl q,fun m => m.2 q⟩
  all_goals
    first | apply concludeC (j.trans ⟨s,gr,u⟩) | apply concludeX (j.trans ⟨s,gr,u⟩)
    refine Emb.trans ?_ i
    let K := fun z => pick M.empty fun x => M.mem x a ∧ read M s x = z
    have eq {x : M.obj} (hx : M.mem x a) : K (read M s x) = x :=
      pick_spec (p:=fun y => M.mem y a ∧ read M s y = read M s x)
        ⟨hx,rfl⟩ (fun y hy => u.2 _ _ hy.1 hx hy.2)
    apply emb (F:=K) (by unfold K; apply V.pick (V.const _); fo)
    constructor
    · intro z hz; obtain ⟨x,hx,rfl⟩ := v _ hz; rwa [eq hx]
    · intro z w hz hw e
      obtain ⟨x,hx,rfl⟩ := v _ hz
      obtain ⟨y,hy,rfl⟩ := v _ hw
      rw [eq hx,eq hy] at e
      exact congrArg _ e

end IU323
