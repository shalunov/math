import IU891NullCount
import IU891NullTags

/-! Turn the exact cut obstruction into a bound on the ranking ordinal
    and compose the internal ranking with the true length-m word map. -/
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
open IU822Internal.Fair (capQ coverQ)
open IU862.Native.Arithmetic (times)

theorem rank_bound (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (b : BorelSet X (bits M) M.omega) (p : ExactMass μ X j (plus k m))
    (h : coverQ X (weight 1 k)) : j ≤ pow m := by
  apply (total j (pow m)).resolve_right
  intro large
  have s := IU821FO.stretch_lt k large
  have scale : times j (pow k) = stretch j k := by
    rw [IU862.Native.Arithmetic.mul_comm]
    exact IU892Transfer.times_pow j k
  have a : IU862.Native.Arithmetic.times 1 (pow (plus k m)) < times j (pow k) := by
    rw [IU862.Native.Arithmetic.one_mul,scale,comm k m,pow,IU821FO.stretch_assoc]
    exact s
  have high := (p 1 (pow k) (pow_pos k)).mpr a
  exact ((positive_below ad hm b (weight 1 k)).mp high).not_cover h

theorem ranks_into_words (hf : Ranks X j f) (h : j ≤ pow m) :
    ∃ g, inj M X (words m) g := by
  have card : IU821FO.Card (fun i => i < j) j :=
    IU821FO.Lists.card (f:=id) ⟨fun _ _ _ _ a => a,fun x =>
      ⟨fun a => ⟨x,a,rfl⟩,by rintro ⟨i,l,rfl⟩; exact l⟩⟩
      (graph_exists (Num.norm (V.root M)))
  obtain ⟨t,range,one⟩ := (IU821FO.embeds_iff card (IU821FO.level_count m)).mpr h
  let r := fun w => asN M (read M f w)
  have rd (w : M.obj) (hw : M.mem w X) : (r w).v = read M f w :=
    congrArg N.v (asN_v (⟨read M f w,Slots.nat_sub j _ (hf.1.2 w hw)⟩ : N M))
  have lt (w : M.obj) (hw : M.mem w X) : r w < j := by
    change M.mem (r w).v j.v
    rw [rd w hw]
    exact hf.1.2 _ hw
  let q := fun w => decode m (val M t (r w))
  have d : V (base M) q := decodeV (Num.const m)
    ((FnV.rd (V.const t)).call (Num.norm ((V.const f).rd (V.root M))))
  refine ⟨_,inj_graph _ _ d (fun _ _ => (in_words _ _).mpr (decode_sub _ _)) ?_⟩
  intro x y a b eq
  have u := range _ (lt x a)
  have v := range _ (lt y b)
  have e := one _ _ (lt x a) (lt y b) (decode_inj u v eq)
  exact hf.2.1 _ _ a b ((rd x a).symm.trans ((congrArg N.v e).trans (rd y b)))

theorem tags_budget (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (op : IU822Internal.DiagProb.openCantor U) (bound : capQ U (weight 1 k)) :
    budget M (tags U) k := by
  intro m
  let n := plus k m
  let X := level (tags U) n
  have sub : M.sub X (words n) :=
    fun w t => (in_words _ _).mpr ((level_mem _ _ _).mp t).1
  obtain ⟨a,j,f,hf,p⟩ := exact_count ad hm n sub
  have cover : coverQ (cells n X) (weight 1 k) :=
    ⟨U,op,level_inside U n,bound⟩
  have small : j ≤ pow m := rank_bound ad hm a p cover
  obtain ⟨g,v,u⟩ := ranks_into_words hf small
  have accept (w : M.obj) (hw : seen M (tags U) w n) : M.mem w X :=
    (level_mem _ _ _).mpr hw
  exact ⟨g,fun w hw => (in_words _ _).mp (v w (accept w hw)),
    fun x y hx hy => u x y (accept x hx) (accept y hy)⟩

end IU891.Timed.NullTransfer
