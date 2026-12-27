import IU891TimedClient
import IU892OrderedMeets

/-! A last child is the literal native append. Its restriction recovers
    the earlier graph at every internal length. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Probability Large Child Miss Small PowerOf)
open IU821FO (AllOpen Dense Borel Rel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed.Uniform
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U P O A B R L H F G x y z b c s t p q e a μ : M.obj}
variable {n i k m : N M} {W T : Word M} {u v r C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {f g h : Γ → M.obj} {d j : Γ → N M}

theorem member : M.mem x (histories i) ↔ MapTo x i.v (bits M) :=
  arrow_power i.v (bits M) x

theorem succ (i : N M) : IU.SmallTests.Succ (S i).v i.v :=
  ReverseZF.succ_spec M _

theorem append_child (hx : MapTo x i.v (bits M)) (hy : M.mem y (bits M)) :
    Child (snoc i x y) x i.v y (bits M) := by
  have a := map_iff.mp hx
  have b : Maps M (S i).v (bits M) (snoc i x y) := by
    apply maps_graph (V.ite ((V.root M).eq (V.const i.v)) (V.const y)
      ((V.const x).rd (V.root M)))
    intro j hj
    split
    · exact hy
    next h => exact a.2 _ (((succ i) j).mp hj |>.resolve_right h)
  refine ⟨_,succ i,map_iff.mpr b,?_,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := (a.1 p).mp hp
    let k : N M := ⟨j,(omega M).closed (zf M) i.ok j hj⟩
    exact (b.1 _).mpr ⟨j,((succ i) j).mpr (.inl hj),
      congrArg (M.ordered j) (snoc_read x y (show k < i from hj)).symm⟩
  · have r := read_at (map_iff.mpr b).1 (show M.mem i.v (S i).v from next i)
    rwa [snoc_last] at r

theorem child_data (hx : MapTo x i.v (bits M)) (h : Child z x i.v y (bits M)) :
    MapTo z (S i).v (bits M) ∧ M.mem y (bits M) ∧ z = snoc i x y ∧
      trunc i z = x ∧ read M z i.v = y := by
  have child := h
  obtain ⟨j,hj,hz,sub,get⟩ := h
  have eq : j = (S i).v := M.ext _ _ fun t => (hj t).trans ((succ i) t).symm
  subst j
  have hy : M.mem y (bits M) := hz.range get
  have e := IU.SmallTests.CategoryPrefix.unique_child (zf M) hx child (append_child hx hy)
  refine ⟨hz,hy,e,?_,get_read hz.1 get⟩
  have old (p : M.obj) (hp : M.mem p i.v) : read M z p = read M x p :=
    get_read hz.1 (get_iff.mpr (sub _ (get_iff.mp (read_at hx.1 hp))))
  have g : Maps M i.v (bits M) (trunc i z) :=
    maps_graph ((V.const z).rd (V.root M)) fun p hp => by
      rw [old _ hp]; exact (map_iff.mp hx).2 _ hp
  exact maps_ext g (map_iff.mp hx) fun p hp =>
    (rd_graph ((V.const z).rd (V.root M)) hp).trans (old p hp)

def answer (c y : M.obj) := encode (eval (reader (decode M c)) (decode M y))

theorem answerV (a : V Δ f) (b : V Δ g) :
    V Δ (fun t => answer (f t) (g t)) :=
  vEncode (evalV (readerV (vDecode a)) (vDecode b))

theorem answer_bit (c y : M.obj) : M.mem (answer c y) (bits M) := bit_mem _

theorem answer_read (c : M.obj) (v : Real M) :
    answer c (encode v) = encode (eval (reader (decode M c)) v) := by
  rw [answer,decode_encode]

end IU891.Timed.Uniform
