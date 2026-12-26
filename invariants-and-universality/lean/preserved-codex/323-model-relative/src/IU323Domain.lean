import IU323Alternatives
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
def Xhat (M : Model.{u}) := cut M (M.power (C M)) (Count M)
theorem memHat : M.mem a (Xhat M) ↔ Small M a := by
  rw [Xhat,cut_spec _ (by unfold Count; fo),M.power_spec]; rfl

def unpack (M : Model.{u}) (n : Nat) (z : M.obj) (i : Fin n) := read M z (tag M i)
theorem unpack_pack (s : Fin n → M.obj) : unpack M n (pack M true s) = s := funext (readPack s)

def Allowed (M : Model.{u}) (b : M.obj) (s : Fin n → M.obj) :=
  (∀ i, M.mem (s i) b) ∧ Function.Injective s
theorem dAllowed {s : Fin n → Γ → M.obj} (b : M.obj) (h : ∀ i, V A (s i)) :
    D A (fun x => Allowed M b (fun i => s i x)) := by
  apply D.and (dAll fun i => (h i).mem (V.const _))
  have u : D A (fun x => ∀ i j, s i x = s j x → i = j) := by
    apply dAll; intro i; apply dAll; intro j
    apply D.imp ((h i).eq (h j))
    by_cases e : i = j
    · exact (D.no _).neg.congr fun _ => by simp [e]
    · exact (D.no _).congr fun _ => by simp [e]
  exact u.congr fun _ => ⟨fun e _ _ => e _ _,fun e _ _ h => e h⟩

def container (M : Model.{u}) (o : Bool) (b : M.obj) :=
  if o then M.power (M.power (M.power (un M M.omega b))) else M.power b
theorem inContainer (o : Bool) (h : ∀ i, M.mem (s i) b) : M.mem (pack M o s) (container M o b) := by
  cases o
  · apply (M.power_spec _ _).mpr
    intro z hz
    obtain ⟨i,rfl⟩ := memRan.mp hz
    exact h i
  · apply (M.power_spec _ _).mpr
    intro z hz
    obtain ⟨i,rfl⟩ := memRan.mp hz
    have p (u v : M.obj) (hu : M.mem u (un M M.omega b)) (hv : M.mem v (un M M.omega b)) :
        M.mem (M.pair u v) (M.power (un M M.omega b)) := by
      apply (M.power_spec _ _).mpr
      intro x hx
      rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> assumption
    have a : M.mem (tag M i) (un M M.omega b) := memUn.mpr (.inl (idx M i.val).ok)
    apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl
    · exact p _ _ a a
    · exact p _ _ a (memUn.mpr (.inr (h i)))

def tuples (M : Model.{u}) (o : Bool) (n : Nat) (b : M.obj) :=
  cut M (container M o b) fun z =>
    ∃ w, Allowed M b (unpack M n w) ∧ pack M o (unpack M n w) = z
theorem memTuples : M.mem a (tuples M o n b) ↔
    ∃ s : Fin n → M.obj, Allowed M b s ∧ pack M o s = a := by
  have d : D (base M) (fun z => ∃ w, Allowed M b (unpack M n w) ∧ pack M o (unpack M n w) = z) := by
    apply D.ex
    have v (i : Fin n) := (V.last (base M)).rd (V.const (tag M i))
    exact (dAllowed b v).and ((vpack o v).eq (V.root M).up)
  rw [tuples,cut_spec _ d]
  refine ⟨fun ⟨_,w,h,k⟩ => ⟨_,h,k⟩,?_⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨inContainer _ hv.1,pack M true v,by rw [unpack_pack]; exact ⟨hv,rfl⟩⟩

def ans (M : Model.{u}) (o : Bool) (e f : M.obj) (s : Fin n → M.obj) :=
  read M f (pack M o (read M e ∘ s))

def fiber (M : Model.{u}) (o : Bool) (n : Nat) (e f y : M.obj) :=
  cut M (tuples M o n (Xhat M)) fun z =>
    ∃ w, Allowed M (Xhat M) (unpack M n w) ∧ pack M o (unpack M n w) = z ∧
      ans M o e f (unpack M n w) = y

theorem fiberLevel (M : Model.{u}) (o : Bool) (n : Nat) (e f y : M.obj) :
    Level M o (fun s : Fin n → M.obj => ans M o e f s = y) (fiber M o n e f y) := by
  intro z
  have d : D (base M) (fun z => ∃ w, Allowed M (Xhat M) (unpack M n w) ∧
      pack M o (unpack M n w) = z ∧ ans M o e f (unpack M n w) = y) := by
    apply D.ex
    have v (i : Fin n) := (V.last (base M)).rd (V.const (tag M i))
    have p := vpack o (fun i => (V.const e).rd (v i))
    exact (dAllowed _ v).and (((vpack o v).eq (V.root M).up).and
      (((V.const f).rd p).eq (V.const y)))
  rw [fiber,cut_spec _ d]
  constructor
  · rintro ⟨_,w,hw,k,r⟩
    exact ⟨_,⟨fun i => memHat.mp (hw.1 i),hw.2⟩,r,k⟩
  · rintro ⟨v,hv,p,rfl⟩
    have h : Allowed M (Xhat M) v := ⟨fun i => memHat.mpr (hv.1 i),hv.2⟩
    exact ⟨memTuples.mpr ⟨_,h,rfl⟩,pack M true v,by rw [unpack_pack]; exact ⟨h,rfl,p⟩⟩

end IU323
