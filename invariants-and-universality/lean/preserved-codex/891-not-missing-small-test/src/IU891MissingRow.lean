import IU891UniformClient

/-! Recover the row itself on a prefix. Its fair law is the one for the
    injective address k ↦ cp s k. The original site retains its base join. -/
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

def rowValue (s : N M) (y : M.obj) := encode (row M (decode M y) s)

theorem rowValueV (s : N M) (h : V Δ a) :
    V Δ (fun t => rowValue s (a t)) :=
  vEncode (rowV (vDecode h) (Num.const s))

def raw (b s : N M) (x : M.obj) := row M (decode M (read M x b.v)) s

def rowGraph (k b s : N M) :=
  graphOn M (histories k) fun x => encode (raw b s x)

theorem row_map (k b s : N M) : MapTo (rowGraph k b s) (histories k) (bits M) :=
  map_iff.mpr (maps_graph (rowValueV s ((V.root M).rd (V.const b.v)))
    (fun _ _ => bit_mem _))

theorem row_get (hx : MapTo x k.v (bits M)) (b s : N M) :
    Get (rowGraph k b s) x (encode (raw b s x)) :=
  get_iff.mpr ((mem_graph _ (rowValueV s ((V.root M).rd (V.const b.v))) _).mpr
    ⟨x,Uniform.member.mpr hx,rfl⟩)

theorem raw_below (lt : b < k) (site : W.site b s.v) (x : M.obj) :
    below M (degree (raw b s x)) (read M (read M (replay W k x) b.v) s.v) := by
  rw [replay_read _ _ lt,inputAt,ite_eq_left site.2.1,vector_get _ _ site.2.2,
    asN_v,below_deg]
  exact join_r _ _

/-- Invert the given injection only at its image. The empty default is
    decoded by the same total graph decoder at all other indices. -/
def inverseAt (F j : M.obj) := pick M.empty (fun a => M.mem (M.ordered a j) F)

theorem inverseAtV (F : M.obj) (h : V Δ a) :
    V Δ (fun t => inverseAt F (a t)) :=
  V.pick (r:=fun t y => M.mem (M.ordered y (a t)) F) (V.const M.empty)
    (((V.last _).ord h.up).mem (V.const F))

theorem countable_fair (ad : AD M) (c : CountableIn A M.omega) :
    Fair M (fun v => ¬ M.mem (encode v) A) := by
  obtain ⟨f,hf,inj⟩ := c
  let seq := fun j : N M => decode M (inverseAt f j.v)
  let P := fun j : N M => fun v : Real M => ¬ below M (degree v) (degree (seq j))
  have d : dataD P := by
    intro Γ₁ Δ₁ i v hi hv
    exact (belowD (V.degree hv) (V.degree (vDecode (inverseAtV f hi.v)))).neg
  apply (fair_all ad d (fun j => avoid_lower (degree (seq j)))).mono
  intro v h a
  obtain ⟨j,l⟩ := hf.1.2.1 _ a
  let i : N M := ⟨j,hf.range l⟩
  have e : inverseAt f j = encode v :=
    pick_spec (p:=fun y => M.mem (M.ordered y j) f) (get_iff.mp l)
      (fun y hy => inj _ _ _ (get_iff.mpr hy) l)
  apply h i
  have same : seq i = v := by
    change decode M (inverseAt f j) = v
    rw [e,decode_encode]
  rw [same,below_deg]
  exact TLe.refl _

theorem row_avoids (ad : AD M) (c : CountableIn A M.omega) (s : N M) :
    Fair M (fun v => ¬ M.mem (rowValue s (encode v)) A) := by
  apply ((row_fair s (fun r => ¬ M.mem (encode r) A)).mpr (countable_fair ad c)).mono
  intro v h
  rwa [rowValue,decode_encode]

end IU891.Timed.Missing
