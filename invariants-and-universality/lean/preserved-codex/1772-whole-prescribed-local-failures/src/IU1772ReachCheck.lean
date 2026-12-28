import IU1772ReachBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

variable {Q : InternalForcing M} {G : Set P.Conditions} {m k' : Nat}


theorem cross_check (h : ∃ p ∈ G, p.val ∈ Q.carrier) :
    val P G (checkName Q x) = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    apply ZFSet.ext
    intro y
    rw [mem_val]
    constructor
    · rintro ⟨τ,p,k,_,rfl⟩
      obtain ⟨u,l,q,_,r⟩ := (mem_checkName Q _ _).mp k
      rw [(pair_inj.mp r).1,ih _ l]
      exact l
    intro yx
    obtain ⟨p,pg,pq⟩ := h
    exact ⟨checkName Q y,p,(mem_checkName Q _ _).mpr ⟨y,yx,_,pq,rfl⟩,pg,(ih _ yx).symm⟩

theorem Quiet.check (h : Quiet P G m x) (u : Quiet P G m Q.carrier) :
    Quiet P G m (checkName Q x) := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rw [Quiet]
    refine ⟨?_,?_,?_⟩
    · intro l
      obtain ⟨_,_,_,_,e⟩ := (mem_checkName Q _ _).mp (deep_wide l).1
      exact not_empty_pair e.symm
    · intro l
      obtain ⟨τ,p,k,g,_⟩ := (mem_val P G _ _).mp (deep_wide l).1
      obtain ⟨_,_,_,q,e⟩ := (mem_checkName Q _ _).mp k
      have w : ∃ p ∈ G, p.val ∈ Q.carrier := ⟨p,g,(pair_inj.mp e).2.symm ▸ q⟩
      rw [cross_check w] at l
      exact h.raw l
    intro e k
    obtain ⟨y,l,p,q,rfl⟩ := (mem_checkName Q _ _).mp k
    exact (ih _ l (h.down l)).ordered (u.down q)

theorem children (q : CheckFragment M) (Q : InternalForcing M) (xm : x ∈ M)
    (hx : Quiet P G m x) (hc : Quiet P G m Q.carrier)
    (l : CheckFormula.LeastGraph M Q.carrier x F) :
    ∀ e ∈ F, Quiet P G m e := by
  induction x using ZFSet.inductionOn generalizing F with
  | _ x ih =>
    have cover (y) (hy : y ∈ x) := CheckFormula.exists_least Q q (Q.down xm hy)
    obtain ⟨S,sm,hs⟩ := q.graphs Q.carrier Q.carrier_mem x xm (by
      intro y hy
      obtain ⟨A,am,k⟩ := cover y hy
      exact ⟨A,am,k,fun _ h j => CheckFormula.least_unique am h k j⟩)
    have entry (A) (a : A ∈ S) := (hs A (Q.down sm a)).mp a
    have v := checkName_mem Q q xm
    let T := insert (pair x (checkName Q x)) (sUnion S)
    have tm : T ∈ M := by
      have eq : ({pair x (checkName Q x)} : ZFSet.{u}) ∪ sUnion S = T := by
        ext; simp [T]
      exact eq ▸ q.union (q.singleton (q.pair xm v)) (q.sUnion sm)
    have root : pair x (checkName Q x) ∈ T := mem_insert _ _
    have corr : CheckFormula.Correct Q T := by
      intro e he
      rcases mem_insert_iff.mp he with rfl|k
      · refine ⟨x,xm,v,rfl,?_⟩
        intro y hy
        obtain ⟨A,am,h⟩ := cover y hy
        exact mem_insert_of_mem _ (mem_sUnion.mpr
          ⟨A,(hs A am).mpr ⟨y,hy,h⟩,CheckFormula.canonical Q q.toGroundBase h.1⟩)
      obtain ⟨A,a,u⟩ := mem_sUnion.mp k
      obtain ⟨_,_,b⟩ := entry A a
      obtain ⟨y,ym,w,e',d⟩ := CheckFormula.correct Q q.toGroundBase b.1.1 _ u
      exact ⟨y,ym,w,e',fun _ j => mem_insert_of_mem _ (mem_sUnion.mpr ⟨A,a,d _ j⟩)⟩
    intro e ef
    have k := l.2 T tm ⟨CheckFormula.valid Q corr,_,v,root⟩ _ ef
    rcases mem_insert_iff.mp k with rfl|a
    · exact hx.ordered (hx.check hc)
    obtain ⟨A,b,p⟩ := mem_sUnion.mp a
    obtain ⟨y,hy,r⟩ := entry _ b
    exact ih _ hy (Q.down xm hy) (hx.down hy) r _ p

end MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
end
