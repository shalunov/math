import CETransport
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {T u Q J G P w v e : M.obj} {i j : Tag M T u}
structure System (M : Model.{u}) (T u Q J G P : M.obj) : Prop where
  quotient : ∀ i : Tag M T u, Presentation i.X (kern M Q i) (kern M J i) (kern M G i)
  iso : ∀ {i j : Tag M T u} {r}, allowed M P i j r →
    Iso M (kern M Q i) (kern M Q j) (kern M J i) (kern M J j) r
  id : ∀ i : Tag M T u, allowed M P i i (diag M (kern M Q i))
  inv : ∀ {i j : Tag M T u} {r}, allowed M P i j r →
    allowed M P j i (flip M (kern M Q i) (kern M Q j) r)
  comp : ∀ {i j k : Tag M T u} {r s}, allowed M P i j r → allowed M P j k s →
    allowed M P i k (mul M (kern M Q i) (kern M Q k) r s)
def pullKeys (M : Model.{u}) (G a b r : M.obj) :=
  pull M (snd M a) (snd M b) (read M G a) (read M G b) r
def pullK (M : Model.{u}) (T Q G : M.obj) :=
  graph M (keys M T) fun a => pullKeys M G a a (diag M (read M Q a))
def pullP (M : Model.{u}) (T G P : M.obj) :=
  rel M (prod M (keys M T) (keys M T)) (relationsBound M) fun z s =>
    ∃ r, M.atPair P z r ∧ s = pullKeys M G (fst M z) (snd M z) r

theorem pullK_at (Q G : M.obj) (i : Tag M T u) : kern M (pullK M T Q G) i =
    pull M i.X.car i.X.car (kern M G i) (kern M G i) (diag M (kern M Q i)) := by
  rw [kern,pullK,read_graph (by unfold pullKeys diag pull rel; pf) (keymem i)]
  simp only [pullKeys,name,token,snd_ord,kern]
variable (S : System M T u Q J G P)
include S
theorem System.pullP_at {s : M.obj} :
    allowed M (pullP M T G P) i j s ↔ ∃ r, allowed M P i j r ∧
      s = pull M i.X.car j.X.car (kern M G i) (kern M G j) r := by
  rw [allowed,pullP,at_rel _ _ _ _ (by unfold pullKeys pull rel; pf)]
  simp only [pullKeys,fst_ord,snd_ord,allowed,name,token,kern]
  refine ⟨fun h => h.2.2,fun h => ⟨(at_prod _ _ _ _).mpr ⟨keymem i,keymem j⟩,?_,h⟩⟩
  obtain ⟨r,k,rfl⟩ := h
  exact relmem (iso_pull (S.quotient i) (S.quotient j) (S.iso (i:=i) (j:=j) k))
theorem System.convert : Book M T u (pullK M T Q G) (pullP M T G P) := by
  constructor
  · intro i; rw [pullK_at]; exact pull_kernel (S.quotient i) (S.iso (S.id i))
  · intro i j s h
    obtain ⟨r,k,rfl⟩ := S.pullP_at.mp h
    exact iso_pull (S.quotient i) (S.quotient j) (S.iso k)
  · intro i j s h
    obtain ⟨r,k,rfl⟩ := S.pullP_at.mp h
    rw [pullK_at,pullK_at]
    exact pull_sat (S.quotient i) (S.quotient j) r
  · intro i j s h
    obtain ⟨r,k,rfl⟩ := S.pullP_at.mp h
    rw [pullK_at,pullK_at]
    exact pull_sound (S.quotient i) (S.quotient j) (S.iso k)
  · intro i; exact S.pullP_at.mpr ⟨_,S.id i,pullK_at _ _ _⟩
  · intro i j s h
    obtain ⟨r,k,rfl⟩ := S.pullP_at.mp h
    exact S.pullP_at.mpr ⟨_,S.inv k,pull_rev (S.quotient i) (S.quotient j) (S.iso k) (S.iso (S.inv k))⟩
  · intro i j k a b h t
    obtain ⟨r,l,rfl⟩ := S.pullP_at.mp h
    obtain ⟨s,m,rfl⟩ := S.pullP_at.mp t
    exact S.pullP_at.mpr ⟨_,S.comp l m,pull_comp (S.quotient i) (S.quotient j) (S.quotient k)
      (S.iso l) (S.iso m) (S.iso (S.comp l m))⟩

omit S
def OriginalRule (M : Model.{u}) {T u : M.obj} (G P : M.obj) (i j : Tag M T u) (w v : M.obj) :=
  ∃ r, allowed M P i j r ∧ ∀ z : Real M, M.atPair r
    (read M (kern M G i) (col M i.X.n.v w z.v)) (read M (kern M G j) (col M j.X.n.v v z.v))
include S
theorem System.raw (p : Presents i.X w) (q : Presents j.X v) :
    Match M (pullP M T G P) i j w v ↔ OriginalRule M G P i j w v := by
  constructor
  · rintro ⟨s,h,l⟩
    obtain ⟨r,k,rfl⟩ := S.pullP_at.mp h
    exact ⟨r,k,fun z => ((at_pull _ _ _ _ _ _ _).mp (l z.v z.sub)).2.2⟩
  · rintro ⟨r,k,l⟩
    exact ⟨_,S.pullP_at.mpr ⟨r,k,rfl⟩,fun z hz => (at_pull _ _ _ _ _ _ _).mpr
      ⟨p.2 ▸ (in_shape _ _).2.2.2 z hz,q.2 ▸ (in_shape _ _).2.2.2 z hz,l ⟨z,hz⟩⟩⟩
theorem System.realize
    (copy : ∀ (n : N M) w, Tuple M n.v w → Full M n.v (liftTuple M e n.v w))
    (pres : ∀ (n m : N M) w v, Tuple M n.v w → Tuple M m.v v →
      joint M n.v m.v (liftTuple M e n.v w) (liftTuple M e m.v v) = joint M n.v m.v w v) :
    ∃ F Y, ∀ (i j : Tag M T u) w v, Presents i.X w → Presents j.X v →
      M.mem (ans M e (field M F i) i.X.n.v w) Y ∧
      (agrees M e (field M F i) (field M F j) i.X.n.v j.X.n.v w v ↔
        OriginalRule M G P i j w v) := by
  let C := pullP M T G P
  refine ⟨coding M T u C,M.power (domain M T u),?_⟩
  intro i j w v p q
  have h : Presents i.X (liftTuple M e i.X.n.v w) := by
    refine ⟨(copy _ _ p.1).1,?_⟩
    have t := in_joint i.X.n.v i.X.n.v (liftTuple M e i.X.n.v w) (liftTuple M e i.X.n.v w)
    have eq := (pres _ _ _ _ p.1 p.1).trans (diag_joint p)
    rw [eq] at t
    apply subeq
    · intro x hx; obtain ⟨y,k⟩ := (projects t).1 x hx; exact ((at_diag _ _ _).mp k).1
    · intro x hx
      have k := (at_diag i.X.car x x).mpr ⟨hx,rfl⟩
      rw [← eq] at k
      exact ((at_joint _ _ _ _ _ _).mp k).1
  refine ⟨?_,(S.convert.converse_on_copy copy pres p q).trans
    ((S.convert.graphRule p q).symm.trans (S.raw p q))⟩
  rw [ans,eval_code h]; exact (M.power_spec _ _).mpr (answer_sub _ _ _ _ _)
end CE321
