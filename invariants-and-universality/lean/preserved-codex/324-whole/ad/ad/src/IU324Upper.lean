import IU324Filters
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

variable {n w v r e u T K Q P i : M.obj}

def liftColor (M : Model.{u}) (u F i : M.obj) :=
  graph M (M.power (prod M (ar M u i).v (space M)))
    (fun w => read M (read M F i) (push M w (ar M u i).v))
def colors (M : Model.{u}) (T u F : M.obj) := graph M T (liftColor M u F)

theorem dliftColor (u F : M.obj) (d : V A f) :
    V A (fun z => liftColor M u F (f z)) := by
  unfold liftColor push ar
  qo

theorem answer (p : Copy M e) (tag : Tag M T u) (F : M.obj)
    (hw : Tuple M tag.X.n.v w) :
    ans M e (field M (colors M T u F) tag) tag.X.n.v w =
    read M (read M F tag.i) (unordered M e tag.X.n.v w) := by
  have mem : M.mem (liftTuple M e tag.X.n.v w)
      (M.power (prod M tag.X.n.v (space M))) := by
    apply (M.power_spec _ _).mpr
    intro z hz
    obtain ⟨j,hj,rfl⟩ := (Bridge.on_graph tag.X.n.v
      (p:=fun k => read M e (read M w k)) (by ob) z).mp hz
    rw [read_graph (p:=fun k => read M e (read M w k)) (by ob) hj]
    exact (at_prod _ _ _ _).mpr ⟨hj,(space_iff _).mpr (p.maps _ (hw.2 _ hj))⟩
  unfold ans field colors
  rw [read_graph (dliftColor _ _ (V.root M)) tag.valid,liftColor,← tag.rank]
  exact read_graph (p:=fun v => read M (read M F tag.i) (push M v tag.X.n.v))
    (by unfold push; ob) mem

def Codes (M : Model.{u}) (T u F e G P : M.obj) :=
  ∀ (i j : Tag M T u) w v, Presents i.X w → Presents j.X v →
    (read M (read M F i.i) (unordered M e i.X.n.v w) =
     read M (read M F j.i) (unordered M e j.X.n.v v) ↔ OriginalRule M G P i j w v)

def Family (M : Model.{u}) (T u F : M.obj) :=
  ∀ i, M.mem i T → CountableToOne M (ar M u i).v (read M F i)

theorem tagged_faithful (p : Copy M e) (sys : System M T u Q J G P)
    (cov : Codes M T u F e G P) (cnt : Family M T u F)
    (tag : Tag M T u) (hw : Presents tag.X w) (dw : Distinct M tag.X.n.v w) :
    Faithful tag.X (kern M G tag) := by
  have c' := cnt tag.i tag.valid
  rw [← tag.rank] at c'
  refine force_faithful p (distinguishes hw dw) c' ?_
  intro v z hv hz eq
  exact (cov tag tag v z hv hz).mpr ⟨_,sys.id tag,fun r =>
    (at_diag _ _ _).mpr ⟨(sys.quotient tag).typed _ (col_mem hv r.sub),eq r⟩⟩

theorem tagged_equal (p : Copy M e) (sys : System M T u Q J G P)
    (cov : Codes M T u F e G P) (cnt : Family M T u F)
    (i j : Tag M T u) (hw : Presents i.X w) (hv : Presents j.X v)
    (dw : Distinct M i.X.n.v w) (dv : Distinct M j.X.n.v v)
    (eq : read M (read M F i.i) (unordered M e i.X.n.v w) =
          read M (read M F j.i) (unordered M e j.X.n.v v)) :
    cl M (push M w i.X.n.v) = cl M (push M v j.X.n.v) := by
  obtain ⟨r,h,t⟩ := (cov i j w v hw hv).mp eq
  exact transport hw hv (sys.quotient i) (sys.quotient j) (sys.iso h)
    (tagged_faithful p sys cov cnt _ hw dw) (tagged_faithful p sys cov cnt _ hv dv) t

def Local (M : Model.{u}) (n a : M.obj) := M.sub a (hat M) ∧ Size M n a

theorem local_tuple (h : Local M n a) :
    ∃ w, Tuple M n w ∧ Distinct M n w ∧ push M w n = a := by
  obtain ⟨sb,w,hw,d,rfl⟩ := h
  exact ⟨w,⟨(Bridge.on_iff _ _).mp hw,fun _ hi => (hat_iff _).mp (sb _ (pushed w hi))⟩,d,rfl⟩

theorem unordered_eq (e n w : M.obj) : unordered M e n w = push M e (push M w n) := by
  apply M.ext
  intro x
  rw [unordered,push_iff,push_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,pushed w hi,lift_read _ _ hi⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (push_iff _ _ _).mp hy
    exact ⟨_,hi,(lift_read _ _ hi).symm⟩

def UniformClosure (M : Model.{u}) (T u F E : M.obj) :=
  ∀ i j, M.mem i T → M.mem j T → ∀ a b,
    Local M (ar M u i).v a → Local M (ar M u j).v b →
    read M (read M F i) (push M E a) = read M (read M F j) (push M E b) →
    cl M a = cl M b

theorem push_eq {E : M.obj} (k : ∀ x, M.mem x (hat M) → read M E x = read M e x)
    (sub : M.sub a (hat M)) : push M E a = push M e a := by
  apply M.ext
  intro y
  rw [push_iff,push_iff]
  exact exists_congr fun x => and_congr_right fun hx => by rw [k _ (sub x hx)]

/-- Every index and every arity in the original well order share one
graph. This even compares colors across different indices and arities. -/
theorem simultaneous (ad : AD M) (ord : Well M T r) (cnt : Family M T u F) :
    ∃ E, injection M E (hat M) (space M) ∧ UniformClosure M T u F E := by
  obtain ⟨e,p,⟨Q,J,G,P,sys,_,_,rule,_,_⟩,_,_⟩ :=
    eqcanon_internal M ad T r ord u (colors M T u F)
  have cov : Codes M T u F e G P := by
    intro i j w v hw hv
    rw [← rule i j w v hw hv,agrees,answer p i F hw.1,answer p j F hv.1]
  obtain ⟨E,inj,k⟩ := copy_graph p
  refine ⟨E,inj,fun i j hi hj a b ha hb eq => ?_⟩
  rw [push_eq k ha.1,push_eq k hb.1] at eq
  obtain ⟨w,hw,dw,rfl⟩ := local_tuple ha
  obtain ⟨v,hv,dv,rfl⟩ := local_tuple hb
  rw [← unordered_eq,← unordered_eq] at eq
  exact tagged_equal p sys cov cnt ⟨i,hi,actual (ar M u i) w,rfl⟩
    ⟨j,hj,actual (ar M u j) v,rfl⟩ (w:=w) (v:=v) ⟨hw,rfl⟩ ⟨hv,rfl⟩ dw dv eq

end IU324AD
