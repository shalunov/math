import IU891MissingTest
import IU891MissingTower

/-! Both sides read one and the same relation on pairs of raw reals.
    The category representative and the supplier row are taken at the
    same typed history. -/
open IU823FO IU881 IU881.Freeze Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode encode_inj)
open IU.SmallTests (MapTo Get HasBoth MeagerIn Thin ManyThin Probability Prefix
  Large Child Miss OuterNull NullBorel Avoids CountableIn SecondGood VerticalNull CoversSecond)
open IU821FO (AllOpen Dense Borel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed.Missing
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {μ ν A B G H L R F x y r t p g q : M.obj}
variable {W T : Word M} {i n k b s : N M} {z v w C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {a : Γ → M.obj} {u : Γ → Real M}

def rawRelation (R : M.obj) :=
  cut M (cross M (IU882.C M) (IU882.C M)) fun p =>
    M.mem (M.ordered (encode (view M (first M p))) (encode (view M (second M p)))) R

theorem raw_relation :
    M.mem (M.ordered z.v v.v) (rawRelation R) ↔ Get R (encode z) (encode v) := by
  have both := in_cross ((IU882.C_spec _).mpr ⟨z,rfl⟩) ((IU882.C_spec _).mpr ⟨v,rfl⟩)
  have d := ((vEncode (RV.view (IU881.firstV (V.root M)))).ord
    (vEncode (RV.view (IU881.secondV (V.root M))))).mem (V.const R)
  rw [rawRelation,mem_cut _ d,and_iff_right both,fst_pair,snd_pair,view_eq,view_eq,get_iff]

theorem vertical_outputs (dom : ∀ (e : N M) (A : M.obj), NullBorel ν A (bits M) M.omega →
    Fair M (fun y => ¬ M.mem (encode (downReal M (join z y) e)) A))
    (vert : VerticalNull ν R (bits M) M.omega) : NullOutputs z (rawRelation R) := by
  intro v e
  obtain ⟨a,sec,nu⟩ := vert.2 _ (bit_mem v)
  apply (dom e a nu).mono
  intro y out hit
  exact out ((sec _).mpr ⟨bit_mem _,raw_relation.mp hit⟩)

theorem hit_exception (L g t : M.obj)
    (no : IU882.Comeager M (fun y => ¬ Detect M L (read M g (IU882.cls y)) t)) :
    ∃ e, MeagerIn e (bits M) M.omega ∧
      ∀ y : Real M, ¬ M.mem (encode y) e → ¬ Detect M L (read M g (IU882.cls y)) t := by
  obtain ⟨e,he⟩ := sep (bits M) (detectD L
    ((V.const g).rd (IU882.vCls (vDecode (V.root M)))) (V.const t))
  refine ⟨e,avoided (fun _ h => ((he _).mp h).1) ?_,fun y out hit => ?_⟩
  · obtain ⟨O,d,f⟩ := no
    refine ⟨O,d,fun y a h => f y a ?_⟩
    have r := ((he _).mp h).2
    rwa [decode_encode] at r
  · exact out ((he _).mpr ⟨bit_mem y,by rwa [decode_encode]⟩)

theorem one_leaf (lt : b < k) (site : W.site b s.v) (hx : MapTo x k.v (bits M))
    (rep : Represents (atHistory W k g x) (assigned L x))
    (second : SecondGood (repTest (histories k) L) (rowGraph k b s) x R (bits M) M.omega)
    (no : IU882.Comeager M (fun y => ¬ Detect M (rawRelation R)
      (read M (atHistory W k g x) (IU882.cls y)) (read M (read M (replay W k x) b.v) s.v))) :
    False := by
  obtain ⟨_,O,d,f⟩ := rep
  obtain ⟨a,h,accept⟩ := second
  obtain ⟨e,m,neg⟩ := hit_exception _ _ _ no
  obtain ⟨y,away,ok,out⟩ := outside_three h (error_meager d) m
  have open_y : AllOpen O y :=
    byContradiction fun bad => ok (error_mem.mpr ⟨bit_mem y,by rwa [decode_encode]⟩)
  let t := eval (reader (assigned L x)) y
  have readout : HasBoth (repTest (histories k) L) x (encode y) (encode t) :=
    (rep_eval (Uniform.member.mpr hx) (bit_mem y)).mpr (by rw [decode_encode])
  have edge := accept _ _ _ (bit_mem y) readout (row_get hx b s) away
  exact neg y out ⟨t,raw b s x,f y open_y,raw_below lt site x,raw_relation.mpr edge⟩

end IU891.Timed.Missing
