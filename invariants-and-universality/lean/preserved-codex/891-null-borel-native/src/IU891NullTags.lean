import IU891NullCuts
import IU881Numeric

/-! One separated set of tags for the open set. All lengths are internal
    and each tag requires its entire binary graph cylinder to lie inside. -/
open IU823FO IU881 Classical
open IU881.Freeze IU881.Shift
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode_encode binary_iff vDecode native_zf)
open IU.SmallTests (MapTo Get BorelSet Borels PositiveAt NullBorel)
open IU821FO (pow pow_pos stretch)
open IU891.Timed.Budget
noncomputable section
namespace IU891.Timed.NullTransfer
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y O U a b c d f g s t r w x y μ : M.obj}
variable {n i j k l m : N M} {z : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {L Q R : Γ → M.obj} {p q : Γ → N M}

theorem cellV (hn : Num A p) (hw : V A L) :
    V A (fun t => cell (p t) (L t)) :=
  vcut (p:=fun t x => traceAt (p t) x = L t) (V.const _)
    ((traceV hn.up (V.last A)).eq hw.up)

def good (U t : M.obj) :=
  ∃ (n : N M) (w : M.obj), t = M.ordered n.v w ∧ M.sub w n.v ∧ M.sub (cell n w) U

theorem goodD (U : M.obj) : D (base M) (good U) := by
  unfold good
  apply D.exN
  apply D.ex
  have n := (Num.norm (V.last (base M))).up
  have w := V.last (base M).up
  exact ((V.root M).up.up.eq (n.v.ord w)).and
    ((dsub w n.v).and (dsub (cellV n w) (V.const _)))

def tags (U : M.obj) :=
  cut M (cross M M.omega (M.power M.omega)) (good U)

theorem tags_mem : M.mem (M.ordered n.v w) (tags U) ↔
    M.sub w n.v ∧ M.sub (cell n w) U := by
  rw [tags,mem_cut _ (goodD U)]
  constructor
  · rintro ⟨_,i,v,e,a,b⟩
    obtain ⟨d,rfl⟩ := op_inj (M:=M) e
    obtain rfl := N.ext d
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨in_cross n.ok ((M.power_spec _ _).mpr (fun _ h => Slots.nat_sub _ _ (a _ h))),
      n,w,rfl,a,b⟩

theorem open_hit (h : IU822Internal.DiagProb.openCantor U) (e : M.mem (encode z) U) :
    ∃ n : N M, hit M (tags U) z.v n := by
  obtain ⟨i,hi,g⟩ := h.2 (encode z) e
  let n : N M := ⟨i,IU862.Native.Bridge.nat_iff.mp hi⟩
  have p := pre_ext n z.v
  refine ⟨n,pre n z.v,tags_mem.mpr ⟨p.1,?_⟩,p⟩
  intro x hx
  obtain ⟨a,b⟩ := cell_mem.mp hx
  have c := (bits_spec x).mp a
  apply g x c
  let v := IU862.Native.Bridge.decode M x
  have y : pre n v.v = pre n z.v := b
  have s := pre_same n v.v
  rw [y] at s
  have u := (IU862.Native.Bridge.agrees_iff v z n).mpr
    (as_agree (s.rev.chain (pre_same n z.v)))
  rw [show encode v = x from encode_decode c] at u
  exact u

theorem seen_inside (e : seen M (tags U) w n) : M.sub (cell n w) U := by
  obtain ⟨_,i,l,s,h,hs,agree⟩ := e
  intro x hx
  obtain ⟨a,b⟩ := cell_mem.mp hx
  let v := IU862.Native.Bridge.decode M x
  have y : pre n v.v = w := b
  have u := pre_same n v.v
  rw [y] at u
  have t : same i w s := fun j hj => agree j.v hj
  have r := (pre_same i v.v).chain ((u.rev.mono l).chain t)
  exact (tags_mem.mp h).2 x (cell_mem.mpr
    ⟨a,word_eq r (pre_ext i v.v).1 hs⟩)

theorem level_inside (U : M.obj) (n : N M) :
    M.sub (cells n (level (tags U) n)) U := by
  intro x hx
  obtain ⟨a,b⟩ := cells_mem.mp hx
  exact seen_inside ((level_mem _ _ _).mp b) x (cell_mem.mpr ⟨a,rfl⟩)

end IU891.Timed.NullTransfer
