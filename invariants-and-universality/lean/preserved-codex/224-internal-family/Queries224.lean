import Actions224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}


def Small (M : Model.{u}) (s : M.obj) :=
  ∃ n : N M, ∃ f, Maps M n.v s f ∧ ∀ z, M.mem z s → ∃ i, M.mem i n.v ∧ read M f i = z

def Query (M : Model.{u}) (I J s : M.obj) := Small M s ∧
  ∀ z, M.mem z s → ∃ i j b, M.mem i I ∧ M.mem j J ∧ M.mem b M.two ∧
    z = M.ordered i (M.ordered j b)

def Pins (M : Model.{u}) (J p : M.obj) := Small M p ∧
  ∀ z, M.mem z p → ∃ j d, M.mem j J ∧ M.mem d (degrees M) ∧ z = M.ordered j d

def Hit (M : Model.{u}) (x o s p : M.obj) :=
  ∃ y, M.mem y o ∧
    (∀ i j b, M.atPair s i (M.ordered j b) → (b = M.one ↔ leD M (read M x i) (read M y j))) ∧
    ∀ j d, M.atPair p j d → read M y j = d

def out (M : Model.{u}) (I G a f t r : M.obj) :=
  read M f (M.ordered t (orbit M I G (draw M I a r)))

def probe (M : Model.{u}) (I G a f t s p : M.obj) :=
  onSet M (space M I (M.power M.omega)) fun r => Hit M (draw M I a r) (out M I G a f t r) s p

def answers (M : Model.{u}) (I G a f U e t : M.obj) :=
  onSet M M.omega fun n => M.mem (probe M I G a f t (read M e n) M.empty) U

def board (M : Model.{u}) (I G a f U e T : M.obj) := graph M T (answers M I G a f U e)

variable [Logic M] {Γ : Type u} {A : Ctx M Γ} (I G a f : M.obj)

theorem hitD {x o s p : Γ → M.obj} (hx : V A x) (ho : V A o) (hs : V A s) (hp : V A p) :
    D A (fun u => Hit M (x u) (o u) (s u) (p u)) := by
  unfold Hit Sets.atPair leD; code224

theorem probeD {t r s p : Γ → M.obj} (ht : V A t) (hr : V A r) (hs : V A s) (hp : V A p) :
    D A (fun u => Hit M (draw M I a (r u)) (out M I G a f (t u) (r u)) (s u) (p u)) :=
  hitD (drawV I a hr) (Logic.get (Logic.fixed f) (Logic.pair ht (orbitV I G (drawV I a hr)))) hs hp

theorem probeV {t s : Γ → M.obj} (ht : V A t) (hs : V A s) (p : M.obj) :
    V A (fun u => probe M I G a f (t u) (s u) p) := by
  unfold probe; apply setV; apply probeD <;> code224

theorem probe_mem (t s p r : M.obj) : M.mem r (probe M I G a f t s p) ↔
    Maps M I (M.power M.omega) r ∧ Hit M (draw M I a r) (out M I G a f t r) s p := by
  rw [probe,on_iff _ (probeD I G a f (Logic.fixed t) Logic.root (Logic.fixed s) (Logic.fixed p)),
    maps_iff]

theorem board_read (U e : M.obj) {T t : M.obj} (ht : M.mem t T) (n : N M) :
    M.mem n.v (read M (board M I G a f U e T) t) ↔
      M.mem (probe M I G a f t (read M e n.v) M.empty) U := by
  have v : V (base M) (answers M I G a f U e) := by
    unfold answers; apply setV; apply Logic.mem
    · apply probeV <;> code224
    code224
  rw [board,lookup v ht,answers,on_iff _ (Logic.mem
    (probeV I G a f (Logic.fixed t) (Logic.get (Logic.fixed e) Logic.root) M.empty)
    (Logic.fixed U)),and_iff_right n.ok]

end IU224
