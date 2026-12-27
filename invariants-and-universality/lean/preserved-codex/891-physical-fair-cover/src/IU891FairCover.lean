import IU891TaggedWords

/-! One-way translation from fair outer covers to the actual tagged-word
    budget at each internal precision. No determinacy assumption is needed. -/

open IU823FO
open InvariantsUniversality.Internal884
open InvariantsUniversality.Internal884.ZF
open InvariantsUniversality.Internal884.Column
noncomputable section

namespace IU891.Cover

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500

variable {M : Model.{u}} {I a b x y f U V W A D : M.obj}

theorem denominator (k : N M) : ∃ d : N M, Embeds (M.power k.v) d.v := by
  obtain ⟨d,_,hd,b⟩ := finite_iff.mp (k_nat k.v k.ok).power
  exact ⟨⟨d,hd⟩,b.emb_rev⟩

theorem native_budget {O : M.obj} {k d : N M}
    (hd : Embeds (M.power k.v) d.v)
    (s : Tape A) (e : Lifted A V W) (q : OpenBound A V (num 1) d.v)
    (h : ∀ (n : N M) w, M.mem (M.ordered n.v w) O ↔ M.sub w n.v ∧ Forced n.v w W) :
    IU881.budget M O k := by
  intro m
  obtain ⟨D,l,sub,cyl⟩ := seen_set h (plus k m)
  have level := level_cost s e q (plus k m).ok sub cyl
  have w := (hd.mul (self_emb D)).trans level
  obtain ⟨g,values,inj⟩ := read_embedding m (shorten k m sub w)
  exact ⟨g,fun x hx => values x ((l x).mpr hx),
    fun x y hx hy => inj x y ((l x).mpr hx) ((l y).mpr hy)⟩

/-- Each physical fair-cover assertion gives the literal native Fair law
    for this event on the same tape. The index can be empty, an arbitrary
    internal finite ordinal, or all of the original model's omega. -/
theorem fairAE_to_native (hI : I = M.omega ∨ M.mem I M.omega) (p : M.obj → Prop) :
    InvariantsUniversality.Internal884.FairAE (prod I M.omega) p →
      IU881.Fair M (fun z : IU823FO.Real M => p (physicalRows I z)) := by
  intro h k
  obtain ⟨d,hd⟩ := denominator k
  obtain ⟨U,o,cover,q⟩ := h d.v d.ok
  obtain ⟨A,s,b⟩ := bijective_on_image (addr_injection hI)
  obtain ⟨V,o',q',inV⟩ := image_cover b o q
  obtain ⟨W,e⟩ := lift_exists A V
  obtain ⟨O,t⟩ := tags (M:=M) W
  refine ⟨O,native_budget hd s e q' t,?_⟩
  intro z hz
  have sub := physical_sub I z
  have member := inV _ _ sub (physical_pull hI z) (cover _ sub hz)
  exact hits (lift_open s o' e) t z ((e.2 z.v z.sub).mpr member)

end IU891.Cover
