import CompleteCopy1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R S σ τ d z : M.obj}

def SignRecord (M : ZFCModel.{0}) (O I Q R S z y : M.obj) :=
  ∃ A m e i p r σ d τ P,
    Components M z A m e i p ∧ p = M.ordered σ d ∧
    Components M y A m e i r ∧ r = M.ordered τ d ∧
    M.Product S A P ∧ M.Map τ P A ∧
    ∀ a x u, M.mem a R → M.mem x A → Mult M σ a x u →
      (∃ v, v = M.ordered O a ∧ Mult M τ v x u) ∧
      (a ≠ Q → ∃ v w, v = M.ordered I a ∧ M.atPair i u w ∧ Mult M τ v x w)

theorem dSignRecord (M : ZFCModel.{0}) (O I Q R S z y : Nat) :
    M.D (fun t => SignRecord M (t O) (t I) (t Q) (t R) (t S) (t z) (t y)) := by
  unfold SignRecord Components Mult
  sets16410

theorem sign_record (s : SignedLine M Q R S) (h : Action G R σ) :
    SignRecord M M.empty M.one Q R S (recordAt G σ d) z ↔
      ∃ τ, z = recordAt G τ d ∧ SignedAction G Q R S σ τ := by
  have pos {a} (ha : M.mem a R) := (s _).mpr (.inl ⟨a,ha,rfl⟩)
  have neg {a} (ha : M.mem a R) (k : a ≠ Q) := (s _).mpr (.inr ⟨a,ha,k,rfl⟩)
  constructor
  · rintro ⟨A,m,e,i,p,r,c,b,t,P,u,j,v,rfl,w,n,l⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp u)
    obtain ⟨rfl,rfl⟩ := ordered_inj j
    have k : Action G S t := ⟨_,w,n⟩
    refine ⟨t,components_iff.mp v,k,?_,?_⟩
    · intro a x ha hx
      obtain ⟨_,rfl,b⟩ := (l _ _ _ ha hx ((h.read G ha hx).mpr rfl)).1
      exact (k.read G (pos ha) hx).mp b
    intro a x ha ne hx
    obtain ⟨_,_,rfl,b,o⟩ := (l _ _ _ ha hx ((h.read G ha hx).mpr rfl)).2 ne
    exact ((k.read G (neg ha ne) hx).mp o).trans (map_at G.unary b).symm
  rintro ⟨t,rfl,k⟩
  obtain ⟨P,w,n⟩ := k.action
  refine ⟨_,_,_,_,_,_,σ,d,t,P,components_iff.mpr rfl,rfl,components_iff.mpr rfl,rfl,w,n,?_⟩
  intro a x u ha hx r
  obtain rfl := (h.read G ha hx).mp r
  exact ⟨⟨_,rfl,(k.action.read G (pos ha) hx).mpr (k.pos _ _ ha hx)⟩,
    fun ne => ⟨_,_,rfl,(G.unary.2 _ (h.mem G ha hx)).2,
      (k.action.read G (neg ha ne) hx).mpr (k.neg _ _ ha ne hx)⟩⟩

end IU1796.History
